import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_5` (best-time-to-buy-and-sell-stock-with-transaction-fee).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-transaction-fee`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.MaxProfit (max_profit)

namespace MaxProfitSpec

theorem tryMk_eq_ok (v : ℤ)
    (h1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v) (h2 : v < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk IScalarTy.I64 v = ok (Aeneas.Std.IScalar.ofIntCore v ⟨h1, h2⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hb1 : (-2:ℤ) ^ 63 ≤ v := by simpa [hnum] using h1
  have hb2 : v < (2:ℤ) ^ 63 := by simpa [hnum] using h2
  rw [dif_pos (show Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true from by
        rw [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq]; omega)]
  rfl

theorem val_ofIntCore (v : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore v h).val = v := by
  obtain ⟨h1, h2⟩ := h
  have hb1 : (-2:ℤ) ^ 63 ≤ v := by simpa [show IScalarTy.I64.numBits = 64 from rfl] using h1
  have hb2 : v < (2:ℤ) ^ 63 := by simpa [show IScalarTy.I64.numBits = 64 from rfl] using h2
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [show IScalarTy.I64.numBits = 64 from rfl]
  rcases le_or_gt 0 v with hv | hv
  · have he : v % 2 ^ 64 = v := by omega
    have hmod : (v % 2 ^ 64).toNat = v.toNat := by rw [he]
    show (if 2 * (v % 2 ^ 64).toNat < 2 ^ 64 then ((v % 2 ^ 64).toNat : ℤ) else ((v % 2 ^ 64).toNat : ℤ) - 2 ^ 64) = v
    rw [hmod, if_pos (by omega)]
    omega
  · have he : v % 2 ^ 64 = v + 2 ^ 64 := by omega
    have hmod : (v % 2 ^ 64).toNat = (v + 2 ^ 64).toNat := by rw [he]
    show (if 2 * (v % 2 ^ 64).toNat < 2 ^ 64 then ((v % 2 ^ 64).toNat : ℤ) else ((v % 2 ^ 64).toNat : ℤ) - 2 ^ 64) = v
    rw [hmod, if_neg (by omega)]
    omega

/-- Addition of two `I64` values, computed on `.val` when in range. -/
theorem add_val (a b : Std.I64)
    (h1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val)
    (h2 : a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (a + b : Result Std.I64) = ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ⟨h1, h2⟩) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add
  exact tryMk_eq_ok _ h1 h2

/-- Subtraction of two `I64` values, computed on `.val`, when in range. -/
theorem sub_val (a b : Std.I64)
    (h1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val - b.val)
    (h2 : a.val - b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (a - b : Result Std.I64) = ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val) ⟨h1, h2⟩) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub
  exact tryMk_eq_ok _ h1 h2

/-- Negation of an `I64` value, computed on `.val`, when in range. -/
theorem neg_val (a : Std.I64)
    (h1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ -a.val)
    (h2 : -a.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (-.a : Result Std.I64) = ok (Aeneas.Std.IScalar.ofIntCore (-a.val) ⟨h1, h2⟩) := by
  show Aeneas.Std.IScalar.neg a = _
  unfold Aeneas.Std.IScalar.neg
  exact tryMk_eq_ok _ h1 h2

/-- Addition of two `Usize` values, computed on `.val`, when in range. -/
theorem usize_add (i j : Usize)
    (h : i.val + j.val ≤ UScalar.cMax UScalarTy.Usize) :
    (i + j : Result Usize) = ok (UScalar.ofNat (i.val + j.val) h) := by
  show UScalar.add i j = _
  unfold UScalar.add
  show UScalar.tryMk UScalarTy.Usize (i.val + j.val) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hclt : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
    have hcmax : UScalar.cMax UScalarTy.Usize = 2 ^ UScalarTy.cNumBits UScalarTy.Usize - 1 :=
      UScalar.cMax_eq_pow_cNumBits _
    have hle : UScalarTy.cNumBits UScalarTy.Usize ≤ UScalarTy.Usize.numBits :=
      UScalarTy.cNumBits_le _
    have hc32 : UScalarTy.cNumBits UScalarTy.Usize = 32 := U32.numBits_eq
    rw [hc32] at hle
    rw [hcmax, hc32]
    calc 2 ^ 32 - 1 < 2 ^ 32 := by omega
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hle
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + j.val) = true := by
    rw [UScalar.check_bounds, decide_eq_true_eq]
    omega
  rw [dif_pos hb]
  show (ok (UScalar.ofNatCore (i.val + j.val) _) : Result Usize) = ok (UScalar.ofNat _ _)
  rfl

variable (prices : Slice Std.I64) (fee : Std.I64) (n : Usize)

theorem slice_getElem? (s : Slice Std.I64) (i : Usize) (h : (i:Nat) < s.val.length) :
    s[i]? = some (s.val[i]) := by
  exact List.getElem?_eq_getElem h

theorem index_usize_in_bounds (s : Slice Std.I64) (i : Usize) (h : (i:Nat) < s.val.length) :
    s.index_usize i = ok (s.val[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [slice_getElem? s i h]

theorem body_eq (cash hold : Std.I64) (i : Usize)
    (h : (i:Nat) < prices.val.length) (hin : i < n) :
    Aegis.MaxProfit.max_profit_loop.body prices fee n cash hold i =
      (do let i1 ← hold + (↑prices)[i]
          let sell_value ← i1 - fee
          let cash1 ← if sell_value > cash then ok sell_value else ok cash
          let buy_value ← cash - (↑prices)[i]
          let hold1 ← if buy_value > hold then ok buy_value else ok hold
          let i2 ← i + 1#usize
          ok (cont (cash1, hold1, i2))) := by
  unfold Aegis.MaxProfit.max_profit_loop.body
  rw [if_pos hin]
  rw [index_usize_in_bounds prices i h]
  simp only [bind_ok]
  rfl

theorem loop_eq (cash hold : Std.I64) (i : Usize) :
    Aegis.MaxProfit.max_profit_loop prices fee n cash hold i =
      (do let r ← Aegis.MaxProfit.max_profit_loop.body prices fee n cash hold i
          match r with
            | cont x => Aegis.MaxProfit.max_profit_loop prices fee n x.1 x.2.1 x.2.2
            | done x => ok x) := by
  unfold Aegis.MaxProfit.max_profit_loop
  conv_lhs => unfold Aeneas.Std.loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The invariant: at loop entry with index `i`, state is `cash = 0` and for every
    index `j` in `[i, n)` we have `hold ≤ -prices[j]`. -/
theorem loop_val (m : Nat) (hn : n.val = prices.val.length)
    (hp : ∀ (j : Nat) (hj : j < prices.val.length),
      1 ≤ (prices.val[j]).val ∧ (prices.val[j]).val < 50000)
    (hfe_lo : 0 ≤ fee.val) (hfe_hi : fee.val < 50000)
    (hmono : ∀ (a b : Nat) (hb : b < prices.val.length) (ha : a < prices.val.length),
      a ≤ b → (prices.val[b]'hb).val ≤ (prices.val[a]'ha).val)
    (hn_small : n.val ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (i : Usize) (cash hold : Std.I64),
    (n : Nat) - (i : Nat) = m →
    cash = (0#i64 : Std.I64) →
    (-50000 ≤ hold.val) →
    (∀ (j : Nat) (hj : j < prices.val.length), (i : Nat) ≤ j →
      hold.val + (prices.val[j]).val ≤ 0) →
    Aegis.MaxProfit.max_profit_loop prices fee n cash hold i = ok (0#i64) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i cash hold hmi hcash hhold_lo hinv
    rw [loop_eq]
    by_cases hin : i < n
    · have hlen : (i : Nat) < prices.val.length := by
        have h1 : (i : Nat) < n.val := hin
        omega
      rw [body_eq prices fee n cash hold i hlen hin]
      set P : Std.I64 := prices[i] with hP
      have hPlo : 1 ≤ P.val := (hp i (by omega)).1
      have hPhi : P.val < 50000 := (hp i (by omega)).2
      have hhold_i : hold.val + P.val ≤ 0 := hinv i (by omega) (le_refl _)
      have hhl : -2 ^ (IScalarTy.I64.numBits - 1) ≤ hold.val := hold.bv.le_toInt
      have hhh : hold.val < 2 ^ (IScalarTy.I64.numBits - 1) := hold.bv.toInt_lt
      have hnum : IScalarTy.I64.numBits = 64 := rfl
      have hb1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ hold.val + P.val := by omega
      have hb2 : hold.val + P.val < 2 ^ (IScalarTy.I64.numBits - 1) := by omega
      rw [add_val hold P hb1 hb2]
      simp only [bind_ok]
      set Q : Std.I64 := Aeneas.Std.IScalar.ofIntCore (hold.val + P.val) ⟨hb1, hb2⟩ with hQ
      have hQval : Q.val = hold.val + P.val := val_ofIntCore _ ⟨hb1, hb2⟩
      have hpos : (0:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
      have hbig : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by rw [hnum]
      have hb3' : -2 ^ (IScalarTy.I64.numBits - 1) ≤ hold.val + P.val - fee.val := by
        rw [hbig]; have := hfe_hi; have := hPlo; have := hhold_lo; omega
      have hb4' : hold.val + P.val - fee.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [hbig]; have := hfe_lo; have := hhold_lo; omega
      have hb3 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ Q.val - fee.val := by
        rw [hQval]; exact hb3'
      have hb4 : Q.val - fee.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [hQval]; exact hb4'
      rw [sub_val Q fee hb3 hb4]
      simp only [bind_ok]
      set R : Std.I64 := Aeneas.Std.IScalar.ofIntCore (Q.val - fee.val) ⟨hb3, hb4⟩ with hR
      have hRval : R.val = Q.val - fee.val := val_ofIntCore _ ⟨hb3, hb4⟩
      have hRle : R.val ≤ 0 := by
        rw [hRval, hQval]; have := hfe_lo; have := hhold_i; omega
      have hnc : ¬ (R > cash) := by
        rw [hcash]
        intro hgt
        have : R.val > (0#i64 : Std.I64).val := hgt
        simp only [show ((0#i64 : Std.I64).val : ℤ) = 0 from rfl] at this
        omega
      rw [if_neg hnc]
      simp only [bind_ok]
      rw [hcash]
      have hb5 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ (0#i64 : Std.I64).val - P.val := by
        rw [show ((0#i64 : Std.I64).val : ℤ) = 0 from rfl, hbig]; have := hPhi; omega
      have hb6 : (0#i64 : Std.I64).val - P.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [show ((0#i64 : Std.I64).val : ℤ) = 0 from rfl, hbig]; have := hPlo; omega
      rw [sub_val (0#i64) P hb5 hb6]
      simp only [bind_ok]
      set B : Std.I64 := Aeneas.Std.IScalar.ofIntCore ((0#i64).val - P.val) ⟨hb5, hb6⟩ with hB
      have hBval : B.val = -P.val := by
        have h := val_ofIntCore ((0#i64 : Std.I64).val - P.val) ⟨hb5, hb6⟩
        show B.val = -P.val
        rw [h, show ((0#i64 : Std.I64).val : ℤ) = 0 from rfl]; ring
      have hi_small : (i : Nat) < UScalar.cMax UScalarTy.Usize := by
        have h1 : (i : Nat) < n.val := hin
        omega
      have hbound : (i : Nat) + (1#usize : UScalar UScalarTy.Usize).val
          ≤ UScalar.cMax UScalarTy.Usize := by
        have h1 : (1#usize : UScalar UScalarTy.Usize).val = 1 := rfl
        rw [h1]; omega
      have hsucc : (i + 1#usize : Result Usize)
          = ok (UScalar.ofNat ((i : Nat) + (1#usize : UScalar UScalarTy.Usize).val) hbound) :=
        usize_add i (1#usize) hbound
      set k : Usize := UScalar.ofNat ((i : Nat) + (1#usize : UScalar UScalarTy.Usize).val) hbound
        with hk
      have hkval : (k : Nat) = (i : Nat) + 1 := by
        rw [hk]
        exact UScalar.ofNatCore_val_eq (UScalar.bound_suffices UScalarTy.Usize _ hbound)
      rw [hsucc]
      by_cases hcase : B > hold
      · rw [if_pos hcase]
        simp only [bind_ok]
        have hnew_inv : ∀ (j : Nat) (hj : j < prices.val.length),
            (k : Nat) ≤ j → B.val + (prices.val[j]).val ≤ 0 := by
          intro j hj hjge
          have hij : i.val < j := by rw [hkval] at hjge; omega
          have hmono_ij : (prices.val[j]'hj).val ≤ (prices.val[i]'hlen).val :=
            hmono i.val j hj hlen (le_of_lt hij)
          have hPij : (prices.val[i]'hlen).val = P.val := rfl
          rw [hBval]; omega
        have hnew_lo : -50000 ≤ B.val := by rw [hBval]; have := hPhi; omega
        refine ih ((n:Nat) - (k : Nat)) ?_ k (0#i64) B ?_ rfl hnew_lo hnew_inv
        · have h1 : (i : Nat) < n.val := hin; rw [hkval]; omega
        · rfl
      · rw [if_neg hcase]
        simp only [bind_ok]
        have hnew_inv : ∀ (j : Nat) (hj : j < prices.val.length),
            (k : Nat) ≤ j → hold.val + (prices.val[j]).val ≤ 0 := by
          intro j hj hjge
          have hij : i.val ≤ j := by rw [hkval] at hjge; omega
          exact hinv j hj hij
        refine ih ((n:Nat) - (k : Nat)) ?_ k (0#i64) hold ?_ rfl hhold_lo hnew_inv
        · have h1 : (i : Nat) < n.val := hin; rw [hkval]; omega
        · rfl
    · have hge : n ≤ i := not_lt.mp hin
      have hbody : Aegis.MaxProfit.max_profit_loop.body prices fee n cash hold i
          = ok (done cash) := by
        unfold Aegis.MaxProfit.max_profit_loop.body
        rw [if_neg hin]
      rw [hbody]
      simp only [bind_ok]
      rw [hcash]

/-- Monotonicity from the adjacent hypothesis: if prices are adjacent-non-increasing then
    they are globally non-increasing. -/
theorem mono_gen
    (hadj : ∀ (i : Nat) (hi : i < prices.val.length - 1),
      (prices.val.get ⟨i + 1, by omega⟩).val ≤ (prices.val.get ⟨i, by omega⟩).val) :
    ∀ (a b : Nat) (hb : b < prices.val.length) (ha : a < prices.val.length),
      a ≤ b → (prices.val.get ⟨b, hb⟩).val ≤ (prices.val.get ⟨a, ha⟩).val := by
  have key : ∀ (d a : Nat) (hb : a + d < prices.val.length) (ha : a < prices.val.length),
      (prices.val.get ⟨a + d, hb⟩).val ≤ (prices.val.get ⟨a, ha⟩).val := by
    intro d
    induction d with
    | zero => intro a hb ha; simp
    | succ d ih =>
      intro a hb ha
      have hadj_idx : a + d < prices.val.length - 1 := by omega
      have hstep := hadj (a + d) hadj_idx
      have hb' : a + d < prices.val.length := by omega
      have hmain := ih a hb' ha
      have hcong : (prices.val.get ⟨a + (d + 1), hb⟩).val
          = (prices.val.get ⟨a + d + 1, by omega⟩).val := by
        congr 1
      rw [hcong]
      exact le_trans hstep hmain
  intro a b hb ha hab
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  have hb_eq : b = a + d := by omega
  subst hb_eq
  exact key d a hb ha

end MaxProfitSpec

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
    intro r hr
    -- length facts
    have hlen_pos' : 0 < prices.val.length := hlen_pos
    have hlen_eq_val : (Slice.len prices).val = prices.val.length := rfl
    have hn_ne : (Slice.len prices) ≠ 0#usize := by
      intro hcontra
      have h0 : (Slice.len prices).val = 0 := by rw [hcontra]; rfl
      omega
    -- the initial index value
    have hidx_small : (0 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
      have hc32 : UScalarTy.cNumBits UScalarTy.Usize = 32 := U32.numBits_eq
      have hle : UScalarTy.cNumBits UScalarTy.Usize ≤ UScalarTy.Usize.numBits :=
        UScalarTy.cNumBits_le _
      rw [hc32] at hle
      calc 0 < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hle
    have h0 : ((UScalar.ofNat 0 (Nat.zero_le _) : Std.Usize) : Nat) < prices.val.length := by
      show (0 : Nat) < prices.val.length
      exact hlen_pos'
    -- monotonicity upgraded to the global form
    have hmono_gen := MaxProfitSpec.mono_gen prices hmono
    -- the loop invariant at start index 1
    have hn_small : (Slice.len prices).val ≤ UScalar.cMax UScalarTy.Usize := by
      rw [hlen_eq_val]
      have hcmax_eq : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by
        have hcmax_def : UScalar.cMax UScalarTy.Usize
            = 2 ^ UScalarTy.cNumBits UScalarTy.Usize - 1 :=
          UScalar.cMax_eq_pow_cNumBits _
        have hc32 : UScalarTy.cNumBits UScalarTy.Usize = 32 := U32.numBits_eq
        rw [hcmax_def, hc32]
      rw [hcmax_eq]; omega
    -- bounds on the negated first price
    have hP0lo : 1 ≤ (prices.val[0]).val := (hprices 0 hlen_pos').1
    have hP0hi : (prices.val[0]).val < 50000 := (hprices 0 hlen_pos').2
    have hlo : -2 ^ (IScalarTy.I64.numBits - 1) ≤ -(prices.val[0]).val := by
      have h63 : IScalarTy.I64.numBits - 1 = 63 := rfl
      rw [h63]; omega
    have hhi : -(prices.val[0]).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      have h63 : IScalarTy.I64.numBits - 1 = 63 := rfl
      rw [h63]; omega
    -- the hold value after the first step
    set hold0 : Std.I64 :=
      Aeneas.Std.IScalar.ofIntCore (-(prices.val[0]).val) ⟨hlo, hhi⟩ with hhold0def
    have hhold0_val : hold0.val = -(prices.val[0]).val :=
      MaxProfitSpec.val_ofIntCore _ ⟨hlo, hhi⟩
    -- the loop returns ok 0, with hold = neg of the first price
    have hloop_eq : Aegis.MaxProfit.max_profit_loop prices fee (Slice.len prices) 0#i64
        hold0 1#usize = ok (0#i64) := by
      refine MaxProfitSpec.loop_val prices fee (Slice.len prices)
        (prices.val.length - 1) rfl hprices hfee_lo hfee_hi hmono_gen hn_small
        (1#usize) (0#i64) hold0 ?_ rfl ?_ ?_
      · -- (n : Nat) - (1#usize).val = length - 1
        show (Slice.len prices).val - (1#usize : UScalar UScalarTy.Usize).val = _
        rw [show ((1#usize : UScalar UScalarTy.Usize).val : Nat) = 1 from rfl]
        rfl
      · -- -50000 ≤ hold.val
        rw [hhold0_val]; omega
      · -- invariant: ∀ j ≥ 1, hold.val + prices[j].val ≤ 0
        intro j hj hjge
        rw [hhold0_val]
        have hmono_j : (prices.val[j]'hj).val ≤ (prices.val[0]'hlen_pos').val :=
          hmono_gen 0 j hj hlen_pos' (by omega)
        omega
    -- the first price, referenced by the hold value
    have hidx0 : ((UScalar.ofNat 0 (Nat.zero_le _) : Std.Usize) : Nat) = 0 := rfl
    -- now unfold max_profit and connect
    have hmp : max_profit prices fee = ok (0#i64) := by
      conv_lhs => unfold Aegis.MaxProfit.max_profit
      rw [if_neg hn_ne]
      rw [MaxProfitSpec.index_usize_in_bounds prices (UScalar.ofNat 0 (Nat.zero_le _)) h0]
      simp only [bind_ok]
      rw [MaxProfitSpec.neg_val ((prices.val[(UScalar.ofNat 0 (Nat.zero_le _) : Std.Usize)] : Std.I64)) hlo hhi]
      simp only [bind_ok]
      exact hloop_eq
    have hr0 : r = (0#i64 : Std.I64) := by
      have h : (ok r : Result Std.I64) = ok (0#i64) := hr.symm.trans hmp
      rw [Result.ok.injEq] at h
      exact h
    rw [hr0]
    rfl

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
