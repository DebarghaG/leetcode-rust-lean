import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_10` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfitScale

/-!
# Scaling lemma for `max_profit_loop`

If `q` is the componentwise `c`-scaling of `prices` (with `c > 0`), then running
`max_profit_loop` on `q` from the scaled initial state `(c * min_price, c * best, i)`
produces `c * r` whenever the run on `prices` from `(min_price, best, i)` produces `r`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MaxProfit

/-- Element-wise scaling relation transported to slice indexing. -/
theorem slice_scale_val (q prices : Slice Std.I64) (c : Int)
    (hq : q.val.map (fun x => x.val) = (prices.val.map (fun x => x.val)).map (fun x => c * x))
    (i : Nat) (hiq : i < q.val.length) (hip : i < prices.val.length) :
    q.val[i].val = c * prices.val[i].val := by
  have hsome_q : q.val[i]? = some (q.val[i]'hiq) := List.getElem?_eq_some_iff.mpr ⟨hiq, rfl⟩
  have hsome_p : prices.val[i]? = some (prices.val[i]'hip) :=
    List.getElem?_eq_some_iff.mpr ⟨hip, rfl⟩
  have e1 : (q.val.map (fun x => x.val))[i]! = q.val[i].val := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, hsome_q]
    simp only [Option.map_some, Option.getD_some]
  have hsome_p' : (prices.val.map (fun x => x.val))[i]? = some (prices.val[i]'hip) := by
    rw [List.getElem?_map, hsome_p]; rfl
  have e2 : ((prices.val.map (fun x => x.val)).map (fun x => c * x))[i]!
      = c * prices.val[i].val := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, hsome_p']
    rfl
  rw [← e1, ← e2, hq]

/-- Continuation of the loop body. -/
def contFun (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64) :
    ControlFlow (I64 × I64 × Std.Usize) I64 → Result I64 :=
  fun r => match r with
    | ControlFlow.cont x => max_profit_loop prices n x.1 x.2.1 x.2.2
    | ControlFlow.done x => Result.ok x

/-- One unfolding step of the loop. -/
theorem loop_step (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64) (i : Std.Usize) :
    max_profit_loop prices n min_price best i =
      max_profit_loop.body prices n min_price best i >>=
        contFun prices n min_price best := by
  conv_lhs => rw [show max_profit_loop prices n min_price best i
      = Aeneas.Std.loop (fun x => match x with
          | (min_price1, best1, i1) => max_profit_loop.body prices n min_price1 best1 i1)
          (min_price, best, i) from rfl]
  unfold Aeneas.Std.loop contFun max_profit_loop
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => dsimp only
  | done x => rfl

/-- Body semantics when the index is out of range: returns `done best`. -/
theorem body_done (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) (hi : ¬ i < n) :
    max_profit_loop.body prices n min_price best i = ok (done best) := by
  unfold max_profit_loop.body
  simp only [hi, if_false]

/-- The "next state" computation of the body, given the read price `p`. -/
def nextStep (prices : Slice Std.I64) (min_price best : Std.I64) (p : Std.I64) :
    Result (I64 × I64) :=
  if p < min_price then ok (p, best)
  else
    do let profit ← p - min_price
       let i1 ← if profit > best then ok profit else ok best
       ok (min_price, i1)

/-- The body's computation in the in-range case, as a single definition. -/
def bodyIn (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) : Result (ControlFlow (I64 × I64 × Std.Usize) I64) :=
  do
    let p ← Slice.index_usize prices i
    let s ← nextStep prices min_price best p
    let i1 ← i + 1#usize
    ok (cont (s.1, s.2, i1))

/-- Body semantics when the index is in range. -/
theorem body_step (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) (hi : i < n) :
    max_profit_loop.body prices n min_price best i = bodyIn prices n min_price best i := by
  unfold max_profit_loop.body bodyIn nextStep
  rw [if_pos hi]
  rfl

set_option maxHeartbeats 4000000 in
/-- One in-range loop step, exposing the recursive call. -/
theorem loop_in (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) (hi : i < n) :
    max_profit_loop prices n min_price best i =
      (do let p ← Slice.index_usize prices i
          let s ← nextStep prices min_price best p
          let i1 ← i + 1#usize
          max_profit_loop prices n s.1 s.2 i1) := by
  rw [loop_step, body_step prices n min_price best i hi]
  show (Slice.index_usize prices i >>= (fun p =>
      nextStep prices min_price best p >>= (fun s =>
        (i + 1#usize) >>= (fun i1 =>
          (ok (cont (s.1, s.2, i1)) :
            Result (ControlFlow (I64 × I64 × Std.Usize) I64)))))) >>= contFun prices n min_price best = _
  rw [bind_assoc_eq]
  congr 1
  funext p
  rw [bind_assoc_eq]
  congr 1
  funext s
  rw [bind_assoc_eq]
  congr 1
  funext i1
  exact Std.pure_bind _ _

/-- In-range indexing succeeds. -/
theorem index_usize_in_range (prices : Slice Std.I64) (i : Std.Usize)
    (hi : (i : Nat) < prices.val.length) :
    Slice.index_usize prices i = ok (prices.val[i]'hi) := by
  have hsome : prices.val[i.val]? = some (prices.val[i.val]'hi) :=
    List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, hsome]
  rfl

/-- Value extraction for the monadic subtraction of two `I64` values, when the
result stays in range. -/
theorem sub_val (a b : Std.I64)
    (hb : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ (a.val - b.val : ℤ) ∧
      (a.val - b.val : ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :
    ∃ v : Std.I64, (a - b : Result Std.I64) = ok v ∧ v.val = a.val - b.val := by
  refine ⟨IScalar.ofIntCore (ty := Std.IScalarTy.I64) (a.val - b.val) hb, ?_, ?_⟩
  · show a.sub b = _
    unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt Result.ofOption
    have hcond : IScalar.check_bounds Std.IScalarTy.I64 (a.val - b.val : ℤ) = true := by
      unfold IScalar.check_bounds
      rw [decide_eq_true_eq]; exact hb
    simp only [hcond, dif_pos]
  · exact IScalar.ofInt_val_eq hb

/-- Comparison is preserved under positive integer scaling. -/
theorem comp_scale (c : Int) (hc : 0 < c) (P MP p mp : Std.I64)
    (hP : (P.val : Int) = c * p.val) (hMP : (MP.val : Int) = c * mp.val) :
    (P < MP) ↔ (p < mp) := by
  rw [IScalar.lt_equiv, IScalar.lt_equiv, hP, hMP]
  constructor
  · intro h; exact lt_of_mul_lt_mul_left h (le_of_lt hc)
  · intro h; exact mul_lt_mul_of_pos_left h hc

/-- Binding the successor index past the current loop index. -/
theorem add_one_bind_Usize {β : Type} (i : Std.Usize)
    (hlt : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (g : Std.Usize → Result β) :
    ((i + 1#usize : Result Std.Usize)) >>= g =
      g (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) >>= g = _
  have hone : ((1#usize : Std.Usize) : Nat) = 1 := rfl
  have hb : UScalar.check_bounds UScalarTy.Usize ((i:Nat) + ((1#usize : Std.Usize):Nat)) = true := by
    unfold UScalar.check_bounds
    show decide ((i:Nat) + ((1#usize : Std.Usize):Nat) < 2 ^ UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_eq, hone]; exact hlt
  simp only [Aeneas.Std.UScalar.add, Aeneas.Std.UScalar.tryMk, Aeneas.Std.UScalar.tryMkOpt,
    Aeneas.Std.Result.ofOption, dif_pos hb]
  rw [bind_tc_ok]
  congr 1

/-- Reduce one in-range step when the next state is `ok (a, b)`. -/
theorem loop_step_reduce (prices : Slice Std.I64) (n : Std.Usize) (mp b : Std.I64)
    (i : Std.Usize) (hlt : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (do let s ← (ok (mp, b) : Result (I64 × I64));
        let i1 ← i + 1#usize;
        max_profit_loop prices n s.1 s.2 i1) =
      max_profit_loop prices n mp b (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) := by
  show (ok (mp, b) : Result (I64 × I64)) >>= (fun s =>
      (i + 1#usize) >>= (fun i1 => max_profit_loop prices n s.1 s.2 i1)) = _
  rw [bind_tc_ok]
  rw [add_one_bind_Usize i hlt (fun i1 => max_profit_loop prices n mp b i1)]

/-- The inner "profit" do-block, when the profit exceeds the best, reduces to
`ok (min, profit)`. -/
theorem profit_block_reduce (mp best pv : Std.I64) (hcase : pv > best) :
    (do let profit ← (ok pv : Result Std.I64);
        let i1 ← if profit > best then ok profit else ok best;
        ok (mp, i1)) =
      (ok (mp, pv) : Result (I64 × I64)) := by
  show (ok pv : Result Std.I64) >>= (fun profit =>
      (if profit > best then ok profit else ok best) >>= (fun i1 => ok (mp, i1))) = _
  rw [bind_tc_ok, if_pos hcase, bind_tc_ok]

/-- The inner "loss" do-block, when the profit does not exceed the best, reduces to
`ok (min, best)`. -/
theorem loss_block_reduce (mp best pv : Std.I64) (hcase : ¬ pv > best) :
    (do let profit ← (ok pv : Result Std.I64);
        let i1 ← if profit > best then ok profit else ok best;
        ok (mp, i1)) =
      (ok (mp, best) : Result (I64 × I64)) := by
  show (ok pv : Result Std.I64) >>= (fun profit =>
      (if profit > best then ok profit else ok best) >>= (fun i1 => ok (mp, i1))) = _
  rw [bind_tc_ok, if_neg hcase, bind_tc_ok]

set_option maxHeartbeats 4000000 in
/-- Scaling lemma for the loop: running on the `c`-scaled slice from the scaled
initial state produces `c * r`. Here the scaled initial state is given by the
`I64` values `MP`, `BM` whose `val`s are `c * mp.val`, `c * b.val`. -/
theorem loop_scale (prices q : Slice Std.I64) (c : Int) (hc : 0 < c)
    (hlenq : q.val.length = prices.val.length)
    (hval : ∀ (j : Nat) (hj : j < prices.val.length),
      q.val[j].val = c * prices.val[j].val)
    (hprice : ∀ (j : Nat) (hj : j < prices.val.length),
      0 ≤ prices.val[j].val ∧ prices.val[j].val ≤ 10000)
    (n : Std.Usize)
    (hn_eq : (n : Nat) = prices.val.length) :
    ∀ (i : Std.Usize) (k : Nat), ((n : Nat) - (i : Nat)) ≤ k →
      ∀ (mp b MP BM : Std.I64),
        (MP.val : Int) = c * mp.val → (BM.val : Int) = c * b.val →
        (0 ≤ mp.val) → (mp.val ≤ 10000) → (0 ≤ b.val) → (b.val ≤ 10000) →
        ∀ r, max_profit_loop prices n mp b i = ok r →
          ∃ R, max_profit_loop q n MP BM i = ok R ∧ (R.val : Int) = c * r.val := by
  intro i k
  revert i
  induction k with
  | zero =>
    intro i hbound mp b MP BM hMP hBM hmp_lo hmp_hi hb_lo hb_hi r hpr
    -- n ≤ i, so both loops terminate immediately
    have hnle : (n : Nat) ≤ (i : Nat) := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hbound)
    have hin : ¬ i < n := Nat.not_lt.mpr hnle
    rw [loop_step prices n mp b i, body_done prices n mp b i hin] at hpr
    rw [bind_tc_ok] at hpr
    simp only [contFun] at hpr
    have hrb : r = b := by
      have h : (Result.ok b : Result Std.I64) = Result.ok r := hpr
      simp_all
    refine ⟨BM, ?_, ?_⟩
    · rw [loop_step q n MP BM i, body_done q n MP BM i hin, bind_tc_ok]
      simp only [contFun]
    · simp only [hrb]; exact hBM
  | succ k ih =>
    intro i hbound mp b MP BM hMP hBM hmp_lo hmp_hi hb_lo hb_hi r hpr
    by_cases hin : i < n
    · -- in-range: peel one step on each slice
      have hnlen : (n : Nat) = prices.val.length := hn_eq
      have hinp : (i : Nat) < prices.val.length := by
        have h1 : (i : Nat) < (n : Nat) := hin
        omega
      have hinq : (i : Nat) < q.val.length := by
        rw [hlenq]; exact hinp
      -- unfold one step on each slice
      rw [loop_in prices n mp b i hin] at hpr
      rw [loop_in q n MP BM i hin]
      -- indexing reads
      have hidx_p : Slice.index_usize prices i = ok (prices.val[i]'hinp) :=
        index_usize_in_range prices i hinp
      have hidx_q : Slice.index_usize q i = ok (q.val[i]'hinq) :=
        index_usize_in_range q i hinq
      rw [hidx_p] at hpr
      rw [hidx_q]
      -- reduce the first bind on each side
      rw [Std.pure_bind] at hpr
      rw [Std.pure_bind]
      -- now: nextStep prices mp b p >>= cont := ok r
      set p := prices.val[i]'hinp with hp_def
      set P := q.val[i]'hinq with hP_def
      have hPval : (P.val : Int) = c * p.val := hval i hinp
      -- the successor index is in range for `Usize`
      have hn_lt : (n : Nat) < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
      have hlt : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have : (i : Nat) < (n : Nat) := hin
        omega
      -- case split on the comparison in nextStep
      by_cases hcmp : p < mp
      · -- prices: new state (p, b); q: new state (P, BM)
        have hcmpQ : P < MP := (comp_scale c hc P MP p mp hPval hMP).mpr hcmp
        rw [nextStep, if_pos hcmp] at hpr
        rw [nextStep, if_pos hcmpQ]
        have hpr_p : max_profit_loop prices n p b (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) = ok r := by
          rw [← loop_step_reduce prices n p b i hlt]; exact hpr
        have hk : (n : Nat) - ((⟨(i : Nat) + 1, hlt⟩ : Std.Usize) : Nat) ≤ k := by
          show (n : Nat) - ((i : Nat) + 1) ≤ k
          omega
        have hp_lo := (hprice i hinp).1
        have hp_hi := (hprice i hinp).2
        obtain ⟨R, hR, hRval⟩ := ih (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) hk p b P BM hPval hBM hp_lo hp_hi hb_lo hb_hi r hpr_p
        refine ⟨R, ?_, hRval⟩
        rw [loop_step_reduce q n P BM i hlt]
        exact hR
      · -- prices: profit branch; q: scaled profit branch
        have hcmpQ : ¬ P < MP := fun h => hcmp ((comp_scale c hc P MP p mp hPval hMP).mp h)
        rw [nextStep, if_neg hcmp] at hpr
        rw [nextStep, if_neg hcmpQ]
        -- value of profit on each side
        have h63 : (2 : ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
          have hb : Std.IScalarTy.I64.numBits = 64 := rfl
          rw [hb]; norm_num
        have hbnd_p : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ (p.val - mp.val : ℤ) ∧
            (p.val - mp.val : ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
          have hp_lo : (0 : ℤ) ≤ p.val := by
            have := (hprice i hinp).1; exact_mod_cast this
          have hp_hi : p.val ≤ 10000 := by
            have := (hprice i hinp).2; exact_mod_cast this
          have hmp_lo : (0 : ℤ) ≤ mp.val := hmp_lo
          have hmp_hi : mp.val ≤ 10000 := hmp_hi
          rw [h63]
          constructor <;> omega
        have hbnd_q : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ (P.val - MP.val : ℤ) ∧
            (P.val - MP.val : ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
          have h1 := IScalar.hmin (ty := Std.IScalarTy.I64) P
          have h2 := IScalar.hmax (ty := Std.IScalarTy.I64) P
          have h3 := IScalar.hmin (ty := Std.IScalarTy.I64) MP
          have h4 := IScalar.hmax (ty := Std.IScalarTy.I64) MP
          rw [h63] at h1 h2 h3 h4 ⊢
          have hP_lo : (0 : ℤ) ≤ P.val := by
            have heq : (P.val : Int) = c * p.val := hPval
            have hp_lo := (hprice i hinp).1
            have : (0 : ℤ) ≤ c * p.val := mul_nonneg (le_of_lt hc) (by exact_mod_cast hp_lo)
            omega
          have hMP_lo : (0 : ℤ) ≤ MP.val := by
            have heq : (MP.val : Int) = c * mp.val := hMP
            have : (0 : ℤ) ≤ c * mp.val := mul_nonneg (le_of_lt hc) (by exact_mod_cast hmp_lo)
            omega
          constructor <;> omega
        obtain ⟨pv, hpv_eq, hpv_val⟩ := sub_val p mp hbnd_p
        obtain ⟨Pv, hPv_eq, hPv_val⟩ := sub_val P MP hbnd_q
        -- Pv.val = c * pv.val
        have hPvval : (Pv.val : Int) = c * pv.val := by
          rw [hpv_val, hPv_val, hPval, hMP]; ring
        -- the comparison outcomes agree
        have hcmp_profit : (pv > b) ↔ (Pv > BM) := by
          have hPV : (Pv.val : Int) = c * pv.val := hPvval
          have hBMval : (BM.val : Int) = c * b.val := hBM
          have hpv_gt : (pv > b) ↔ (b.val : Int) < (pv.val : Int) := by
            rw [gt_iff_lt]; exact IScalar.lt_equiv b pv
          have hPv_gt : (Pv > BM) ↔ (BM.val : Int) < (Pv.val : Int) := by
            rw [gt_iff_lt]; exact IScalar.lt_equiv BM Pv
          rw [hpv_gt, hPv_gt]
          constructor
          · intro h
            have hgt : (Pv.val : Int) > BM.val := by
              rw [hPV, hBMval]; exact mul_lt_mul_of_pos_left h hc
            exact hgt
          · intro h
            have hgt : (Pv.val : Int) > BM.val := h
            rw [hPV, hBMval] at hgt
            exact lt_of_mul_lt_mul_left hgt (le_of_lt hc)
        -- reduce the profit subtraction on each side
        rw [hpv_eq] at hpr
        rw [hPv_eq]
        -- both sides: let i1 ← if profit > best then ok profit else ok best; ok (min, i1)
        by_cases hcase : pv > b
        · -- profit branch taken on both sides
          rw [profit_block_reduce mp b pv hcase] at hpr
          rw [profit_block_reduce MP BM Pv (hcmp_profit.mp hcase)]
          have hk : (n : Nat) - ((⟨(i : Nat) + 1, hlt⟩ : Std.Usize) : Nat) ≤ k := by
            show (n : Nat) - ((i : Nat) + 1) ≤ k
            omega
          have hpr_p : max_profit_loop prices n mp pv (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) = ok r := by
            rw [← loop_step_reduce prices n mp pv i hlt]; exact hpr
          -- new states: (mp, pv) on prices, (MP, Pv) on q
          have h63 : (2 : ℤ) ^ (Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
            have hb : Std.IScalarTy.I64.numBits = 64 := rfl
            rw [hb]; norm_num
          have hmp_le : mp.val ≤ p.val := by
            have : mp ≤ p := not_lt.mp hcmp
            exact this
          have hpv_lo : (0 : ℤ) ≤ pv.val := by
            have heq : (pv.val : Int) = (p.val : Int) - (mp.val : Int) := hpv_val
            have hp_lo := (hprice i hinp).1
            have hp_hi := (hprice i hinp).2
            have : (mp.val : Int) ≤ (p.val : Int) := by exact_mod_cast hmp_le
            omega
          have hpv_hi : pv.val ≤ 10000 := by
            have heq : (pv.val : Int) = (p.val : Int) - (mp.val : Int) := hpv_val
            have hp_hi := (hprice i hinp).2
            have hp_lo := (hprice i hinp).1
            have : (mp.val : Int) ≤ (p.val : Int) := by exact_mod_cast hmp_le
            have hp10000 : (p.val : Int) ≤ 10000 := by exact_mod_cast hp_hi
            omega
          obtain ⟨R, hR, hRval⟩ := ih (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) hk mp pv MP Pv hMP hPvval hmp_lo hmp_hi hpv_lo hpv_hi r hpr_p
          exact ⟨R, by rw [loop_step_reduce q n MP Pv i hlt]; exact hR, hRval⟩
        · -- loss branch: best preserved on both sides
          rw [loss_block_reduce mp b pv hcase] at hpr
          rw [loss_block_reduce MP BM Pv (fun h => hcase (hcmp_profit.mpr h))]
          have hk : (n : Nat) - ((⟨(i : Nat) + 1, hlt⟩ : Std.Usize) : Nat) ≤ k := by
            show (n : Nat) - ((i : Nat) + 1) ≤ k
            omega
          have hpr_p : max_profit_loop prices n mp b (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) = ok r := by
            rw [← loop_step_reduce prices n mp b i hlt]; exact hpr
          obtain ⟨R, hR, hRval⟩ := ih (⟨(i : Nat) + 1, hlt⟩ : Std.Usize) hk mp b MP BM hMP hBM hmp_lo hmp_hi hb_lo hb_hi r hpr_p
          exact ⟨R, by rw [loop_step_reduce q n MP BM i hlt]; exact hR, hRval⟩
    · -- out of range: both terminate
      have hnlen : (n : Nat) ≤ (i : Nat) := Nat.not_lt.mp hin
      rw [loop_step prices n mp b i, body_done prices n mp b i hin, bind_tc_ok] at hpr
      simp only [contFun] at hpr
      have hrb : r = b := by
        have h : (Result.ok b : Result Std.I64) = Result.ok r := hpr
        simp_all
      refine ⟨BM, ?_, ?_⟩
      · rw [loop_step q n MP BM i, body_done q n MP BM i hin, bind_tc_ok]
        simp only [contFun]
      · simp only [hrb]; exact hBM

end Aegis.MaxProfit

end -- Aegis.MaxProfitScale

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
    intro r r' hpr hqr
    -- length facts
    have hlenpos : 0 < prices.val.length := hlen
    have hn_eq : ((Slice.len prices : Std.Usize) : Nat) = prices.val.length :=
      Slice.len_val prices
    -- q length equals prices length
    have hlenq : q.val.length = prices.val.length := by
      have h1 : (vals q).length = q.val.length := by unfold vals; rw [List.length_map]
      have h2 : (vals prices).length = prices.val.length := by unfold vals; rw [List.length_map]
      rw [← h1, hq, List.length_map, h2]
    -- element-wise scaling
    have hval : ∀ (j : Nat) (hj : j < prices.val.length),
        q.val[j].val = c * prices.val[j].val := by
      intro j hj
      have hjq : j < q.val.length := by rw [hlenq]; exact hj
      exact Aegis.MaxProfit.slice_scale_val q prices c hq j hjq hj
    -- price bounds
    have hprice : ∀ (j : Nat) (hj : j < prices.val.length),
        0 ≤ prices.val[j].val ∧ prices.val[j].val ≤ 10000 := hbound
    -- unfold max_profit on both slices
    have hnzero : (Slice.len prices) ≠ 0#usize := by
      intro hcontra
      have : ((Slice.len prices : Std.Usize) : Nat) = 0 := by rw [hcontra]; rfl
      omega
    -- unfold max_profit on both slices
    rw [Aegis.MaxProfit.max_profit] at hpr hqr
    rw [if_neg hnzero] at hpr
    have hqzero : (Slice.len q) ≠ 0#usize := by
      intro hcontra
      have h1 : ((Slice.len q : Std.Usize) : Nat) = q.val.length := Slice.len_val q
      have h0 : ((Slice.len q : Std.Usize) : Nat) = 0 := by rw [hcontra]; rfl
      rw [h1] at h0
      omega
    rw [if_neg hqzero] at hqr
    -- unify the length of q with that of prices so the loop bounds match
    have hlen_u : (Slice.len q) = (Slice.len prices) := by
      have h : ((Slice.len q : Std.Usize) : Nat) = ((Slice.len prices : Std.Usize) : Nat) := by
        rw [Slice.len_val, Slice.len_val]; exact hlenq
      exact UScalar.val_eq_imp_iff.mpr h
    rw [hlen_u] at hqr
    -- index reads
    have hidx0_p : Slice.index_usize prices (0#usize)
        = ok (prices.val[((0#usize : Std.Usize) : Nat)]'hlenpos) := by
      have h := Aegis.MaxProfit.index_usize_in_range prices (0#usize) (by simpa using hlenpos)
      exact h
    have hjq : ((0#usize : Std.Usize) : Nat) < q.val.length := by
      rw [hlenq]; simpa using hlenpos
    have hidx0_q : Slice.index_usize q (0#usize)
        = ok (q.val[((0#usize : Std.Usize) : Nat)]'hjq) := by
      exact Aegis.MaxProfit.index_usize_in_range q (0#usize) hjq
    -- set up the initial min_price / best values
    set mp : Std.I64 := prices.val[((0#usize : Std.Usize) : Nat)]'hlenpos with hmp_def
    set M : Std.I64 := q.val[((0#usize : Std.Usize) : Nat)]'hjq with hM_def
    have hMval : (M.val : Int) = c * mp.val :=
      Aegis.MaxProfit.slice_scale_val q prices c hq 0 hjq hlenpos
    -- bounds on mp and best (=0)
    have hmp_lo : (0 : Int) ≤ mp.val := by
      have := (hbound 0 hlenpos).1; exact_mod_cast this
    have hmp_hi : mp.val ≤ 10000 := by
      have := (hbound 0 hlenpos).2; exact_mod_cast this
    have hz0 : ((0#i64 : Std.I64).val) = 0 :=
      IScalar.ofInt_val_eq (IScalar.bound_suffices Std.IScalarTy.I64 0 (of_decide_eq_true (id (Eq.refl true))))
    have hb_lo : (0 : Int) ≤ (0#i64 : Std.I64).val := by rw [hz0]
    have hb_hi : ((0#i64 : Std.I64).val) ≤ 10000 := by rw [hz0]; norm_num
    -- unfold both loop runs
    have hpr_loop : Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) mp (0#i64) (1#usize) = ok r := by
      have heq : (do let min_price ← Slice.index_usize prices (0#usize); Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) min_price 0#i64 1#usize) = Aegis.MaxProfit.max_profit_loop prices (Slice.len prices) mp (0#i64) (1#usize) := by
        rw [hidx0_p]; exact bind_tc_ok _ _
      rw [heq] at hpr
      exact hpr
    have hqr_loop : Aegis.MaxProfit.max_profit_loop q (Slice.len prices) M (0#i64) (1#usize) = ok r' := by
      have heq : (do let min_price ← Slice.index_usize q (0#usize); Aegis.MaxProfit.max_profit_loop q (Slice.len prices) min_price 0#i64 1#usize) = Aegis.MaxProfit.max_profit_loop q (Slice.len prices) M (0#i64) (1#usize) := by
        rw [hidx0_q]; exact bind_tc_ok _ _
      rw [heq] at hqr
      exact hqr
    -- apply the scaling lemma
    have hk : ((Slice.len prices : Std.Usize) : Nat) - ((1#usize : Std.Usize) : Nat) ≤
        prices.val.length - 1 := by
      show prices.val.length - 1 ≤ prices.val.length - 1
      omega
    obtain ⟨R, hR, hRval⟩ := Aegis.MaxProfit.loop_scale prices q c hc hlenq hval hprice
      (Slice.len prices) hn_eq (1#usize) (prices.val.length - 1) hk
      mp (0#i64) M (0#i64) hMval (by rw [hz0]; ring) hmp_lo hmp_hi hb_lo hb_hi r hpr_loop
    -- conclude
    have hreq : r'.val = R.val := by
      have h2 : R.val = r'.val := by
        have h' : (Result.ok R : Result Std.I64) = Result.ok r' := by
          rw [← hR]; exact hqr_loop
        simp_all
      exact h2.symm
    rw [hreq]
    exact_mod_cast hRval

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
