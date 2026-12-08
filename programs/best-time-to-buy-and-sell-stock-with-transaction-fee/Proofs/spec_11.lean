import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_11` (best-time-to-buy-and-sell-stock-with-transaction-fee).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Shift

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.MaxProfit

namespace Aegis.MaxProfit.Shift

/-- `add` on `Std.I64` succeeds and computes the integer sum, when the sum is in range. -/
theorem add_eq (a b : Std.I64)
    (h : IScalar.cMin IScalarTy.I64 ≤ a.val + b.val ∧ a.val + b.val ≤ IScalar.cMax IScalarTy.I64) :
    ∃ x : Std.I64, a + b = ok x ∧ x.val = a.val + b.val := by
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    have := IScalar.bound_suffices IScalarTy.I64 (a.val + b.val)
      ⟨by simpa using h.1, by simpa using h.2⟩
    simp only [decide_eq_true_eq]; exact this
  refine ⟨Std.I64.ofInt (a.val + b.val) ⟨by simpa using h.1, by simpa using h.2⟩, ?_, ?_⟩
  · show a + b = ok (Std.I64.ofInt (a.val + b.val) _)
    rw [show a + b = IScalar.tryMk IScalarTy.I64 (a.val + b.val) from rfl]
    unfold IScalar.tryMk IScalar.tryMkOpt
    rw [dif_pos hb]; rfl
  · exact IScalar.ofInt_val_eq _

/-- `sub` on `Std.I64` succeeds and computes the integer difference, when in range. -/
theorem sub_eq (a b : Std.I64)
    (h : IScalar.cMin IScalarTy.I64 ≤ a.val - b.val ∧ a.val - b.val ≤ IScalar.cMax IScalarTy.I64) :
    ∃ x : Std.I64, a - b = ok x ∧ x.val = a.val - b.val := by
  have hb : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true := by
    have := IScalar.bound_suffices IScalarTy.I64 (a.val - b.val)
      ⟨by simpa using h.1, by simpa using h.2⟩
    simp only [decide_eq_true_eq]; exact this
  refine ⟨Std.I64.ofInt (a.val - b.val) ⟨by simpa using h.1, by simpa using h.2⟩, ?_, ?_⟩
  · show a - b = ok (Std.I64.ofInt (a.val - b.val) _)
    rw [show a - b = IScalar.tryMk IScalarTy.I64 (a.val - b.val) from rfl]
    unfold IScalar.tryMk IScalar.tryMkOpt
    rw [dif_pos hb]; rfl
  · exact IScalar.ofInt_val_eq _

/-- Negation on `Std.I64` succeeds and computes the integer negation, when the value is
    strictly in range (so that its negation is also in range). -/
theorem neg_eq_ok (p : Std.I64)
    (hb : IScalar.cMin IScalarTy.I64 < p.val ∧ p.val < IScalar.cMax IScalarTy.I64) :
    IScalar.neg p = ok (Std.I64.ofInt (-p.val)
      (by
        have hcmin : IScalar.cMin IScalarTy.I64 = -2 ^ (64 - 1) := rfl
        have hcmax : IScalar.cMax IScalarTy.I64 = 2 ^ (64 - 1) - 1 := rfl
        simp only [show (64 : ℕ) - 1 = 63 from rfl] at *
        exact ⟨by omega, by omega⟩)) := by
  show IScalar.neg p = ok _
  rw [show IScalar.neg p = IScalar.tryMk IScalarTy.I64 (-p.val) from rfl]
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hcheck : IScalar.check_bounds IScalarTy.I64 (-p.val) = true := by
    have hlo : IScalar.cMin IScalarTy.I64 ≤ -p.val := by
      have hcmin : IScalar.cMin IScalarTy.I64 = -2 ^ (64 - 1) := rfl
      have hcmax : IScalar.cMax IScalarTy.I64 = 2 ^ (64 - 1) - 1 := rfl
      simp only [show (64 : ℕ) - 1 = 63 from rfl] at *
      omega
    have hhi : -p.val ≤ IScalar.cMax IScalarTy.I64 := by
      have hcmin : IScalar.cMin IScalarTy.I64 = -2 ^ (64 - 1) := rfl
      have hcmax : IScalar.cMax IScalarTy.I64 = 2 ^ (64 - 1) - 1 := rfl
      simp only [show (64 : ℕ) - 1 = 63 from rfl] at *
      omega
    have := IScalar.bound_suffices IScalarTy.I64 (-p.val) ⟨hlo, hhi⟩
    simp only [decide_eq_true_eq]
    simpa using this
  rw [dif_pos hcheck]; rfl

/-- In-bounds index lookup succeeds. -/
theorem index_usize_inbounds {α} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val.get ⟨i.val, h⟩) := by
  unfold Slice.index_usize
  have key : v[i]? = some (v.val.get ⟨i.val, h⟩) := by
    have e : v[i]? = v.val[i.val]? := rfl
    rw [e]; exact (List.getElem_eq_iff h).mp rfl
  rw [key]

/-- Range invariant on a (cash, hold) state. -/
def Inv (cq hq cp hp : Std.I64) (i : Std.Usize) : Prop :=
  0 ≤ cq.val ∧ cq.val ≤ 50000 * (i.val : Int) ∧
  -50000 ≤ hq.val ∧ hq.val ≤ cq.val ∧
  0 ≤ cp.val ∧ cp.val ≤ 50000 * (i.val : Int) ∧
  -50000 ≤ hp.val ∧ hp.val ≤ cp.val

/-- State correspondence between the `q`-computation and the `prices`-computation. -/
def Rel (d cq hq cp hp : Std.I64) : Prop :=
  cq.val = cp.val ∧ hq.val = hp.val - d.val

/-- Incrementing the loop index by one succeeds when there is no overflow. -/
theorem usize_add_one_ok (i : Std.Usize) (h : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    i + 1#usize = ok (Std.Usize.ofNat (i.val + 1) (by simpa using h)) := by
  show UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    have := UScalar.bound_suffices UScalarTy.Usize (i.val + 1) (by simpa using h)
    simpa using this
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos hb]; rfl

/-- The loop on `q` mirrors the loop on `prices`, by strong induction on the number of
    remaining steps `k`. -/
theorem loop_mirror (prices q : Slice Std.I64) (fee : Std.I64) (d : Std.I64)
    (hlen : q.val.length = prices.val.length)
    (hqrel : ∀ (i : Nat) (hi : i < q.val.length),
      (q.val.get ⟨i, hi⟩).val = (prices.val.get ⟨i, by omega⟩).val + d.val)
    (hpr : ∀ (j : Nat) (hj : j < prices.val.length),
      1 ≤ (prices.val.get ⟨j, hj⟩).val ∧ (prices.val.get ⟨j, hj⟩).val < 50000)
    (hqub : ∀ (j : Nat) (hj : j < q.val.length),
      1 ≤ (q.val.get ⟨j, hj⟩).val ∧ (q.val.get ⟨j, hj⟩).val < 50000)
    (hfee_lo : 0 ≤ fee.val) (hfee_hi : fee.val < 50000) :
    ∀ (k : Nat) (n : Std.Usize) (cq hq cp hp : Std.I64) (i : Std.Usize),
      n.val = prices.val.length →
      n.val = q.val.length →
      n.val ≤ 50000 →
      i.val + k = n.val →
      Inv cq hq cp hp i → Rel d cq hq cp hp →
      max_profit_loop q fee n cq hq i = max_profit_loop prices fee n cp hp i := by
  intro k
  induction k with
  | zero =>
    intro n cq hq cp hp i hnp hnq hn50000 hik hInv hRel
    -- i.val = n.val, loop terminates immediately
    have hin : ¬ (i < n) := by rw [UScalar.lt_equiv]; omega
    unfold max_profit_loop
    rw [loop.eq_1, loop.eq_1]
    simp only [max_profit_loop.body.eq_1, if_neg hin]
    have hcp : cq = cp := IScalar.val_eq_imp cq cp hRel.1
    rw [hcp]
    simp
  | succ k ih =>
    intro n cq hq cp hp i hnp hnq hn50000 hik hInv hRel
    have hin : i < n := by rw [UScalar.lt_equiv]; omega
    have hin' : i.val < n.val := by rw [UScalar.lt_equiv] at hin; exact hin
    have hiq : i.val < q.val.length := by omega
    have hip : i.val < prices.val.length := by omega
    unfold max_profit_loop
    rw [loop.eq_1, loop.eq_1]
    simp only [max_profit_loop.body.eq_1, if_pos hin]
    simp only [index_usize_inbounds q i hiq, index_usize_inbounds prices i hip]
    -- key value facts
    obtain ⟨hcq, hhq⟩ := hRel
    obtain ⟨hcq_lo, hcq_hi, hhq_lo, hhq_hi, hcp_lo, hcp_hi, hhp_lo, hhp_hi⟩ := hInv
    have hprice : (q.val.get ⟨i.val, hiq⟩).val = (prices.val.get ⟨i.val, hip⟩).val + d.val :=
      hqrel i.val hiq
    have hq_lo := hqub i.val hiq
    have hp_lo := hpr i.val hip
    have hcmin : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
    have hcmax : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
    -- abbreviations
    set gq := q.val.get ⟨i.val, hiq⟩ with hgq
    set gp := prices.val.get ⟨i.val, hip⟩ with hgp
    -- range facts
    have hgq_lo : (1 : Int) ≤ gq.val := hq_lo.1
    have hgq_hi : gq.val < 50000 := hq_lo.2
    have hp_lo' : (1 : Int) ≤ gp.val := hp_lo.1
    have hp_hi : gp.val < 50000 := hp_lo.2
    -- add on q side
    obtain ⟨aq, haq_eq, haq_val⟩ :=
      add_eq hq gq ⟨by show IScalar.cMin IScalarTy.I64 ≤ hq.val + gq.val; rw [hcmin]; omega, by rw [hcmax]; omega⟩
    obtain ⟨ap, hap_eq, hap_val⟩ :=
      add_eq hp gp ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩
    simp only [bind_ok, haq_eq, hap_eq]
    -- aq and ap have the same value
    have haqap : aq.val = ap.val := by rw [haq_val, hap_val, hhq, hprice]; ring
    have haq_eq_ap : aq = ap := IScalar.val_eq_imp aq ap haqap
    -- value of gq in terms of gp
    have hgq_gp : gq.val = gp.val + d.val := by rw [hprice]
    -- value of aq
    have haq_val' : aq.val = hp.val + gp.val := by rw [haq_val, hhq, hprice]; ring
    -- bounds for aq.val
    have haq_lo : IScalar.cMin IScalarTy.I64 ≤ aq.val - fee.val := by
      rw [hcmin]; omega
    have haq_hi : aq.val - fee.val ≤ IScalar.cMax IScalarTy.I64 := by
      rw [hcmax]; omega
    -- bounds for ap.val - fee.val
    have hap_lo : IScalar.cMin IScalarTy.I64 ≤ ap.val - fee.val := by
      rw [hcmin]; omega
    have hap_hi : ap.val - fee.val ≤ IScalar.cMax IScalarTy.I64 := by
      rw [hcmax]; omega
    -- bounds for cq.val - gq.val
    have hcq_lo' : IScalar.cMin IScalarTy.I64 ≤ cq.val - gq.val := by
      rw [hcmin]; omega
    have hcq_hi' : cq.val - gq.val ≤ IScalar.cMax IScalarTy.I64 := by
      rw [hcmax]; omega
    -- bounds for cp.val - gp.val
    have hcp_lo' : IScalar.cMin IScalarTy.I64 ≤ cp.val - gp.val := by
      rw [hcmin]; omega
    have hcp_hi' : cp.val - gp.val ≤ IScalar.cMax IScalarTy.I64 := by
      rw [hcmax]; omega
    -- sub on q side: aq - fee
    obtain ⟨sq, hsq_eq, hsq_val⟩ :=
      sub_eq aq fee ⟨haq_lo, haq_hi⟩
    obtain ⟨sp, hsp_eq, hsp_val⟩ :=
      sub_eq ap fee ⟨hap_lo, hap_hi⟩
    -- sub on q side: cq - gq
    obtain ⟨bq, hbq_eq, hbq_val⟩ :=
      sub_eq cq gq ⟨hcq_lo', hcq_hi'⟩
    obtain ⟨bp, hbp_eq, hbp_val⟩ :=
      sub_eq cp gp ⟨hcp_lo', hcp_hi'⟩
    simp only [bind_ok, hsq_eq, hsp_eq, hbq_eq, hbp_eq]
    -- sell values equal
    have hsq_sp : sq.val = sp.val := by rw [hsq_val, hsp_val, haq_eq_ap]
    have hsq_eq_sp : sq = sp := IScalar.val_eq_imp sq sp hsq_sp
    -- conditions coincide
    have hcond_sell : (sq > cq) ↔ (sp > cp) := by
      simp only [gt_iff_lt, IScalar.lt_equiv, hsq_val, hsp_val, haq_eq_ap, hcq]
    -- buy values: bq.val = bp.val - d.val
    have hbq_bp : bq.val = bp.val - d.val := by
      rw [hbq_val, hbp_val, hcq, hgq_gp]; ring
    -- hold conditions coincide
    have hcond_buy : (bq > hq) ↔ (bp > hp) := by
      simp only [gt_iff_lt, IScalar.lt_equiv, hbq_val, hbp_val, hhq]; omega
    -- explicit values of sq, sp, bq, bp
    have hsq_v : sq.val = hp.val + gp.val - fee.val := by rw [hsq_val, haq_val']
    have hbq_v : bq.val = cp.val - gp.val - d.val := by
      rw [hbq_val, hcq, hgq_gp]; ring
    have hbp_v : bp.val = cp.val - gp.val := by rw [hbp_val]
    have hsp_v : sp.val = hp.val + gp.val - fee.val := by rw [hsp_val, hap_val]
    -- next index
    have hinob : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
      have h1 : UScalar.cMax UScalarTy.Usize = 4294967295 := rfl
      have h2 : i.val < n := hin'
      rw [h1]; omega
    set i2 : Std.Usize := Std.Usize.ofNat (i.val + 1) (by simpa using hinob) with hi2def
    have hi2_val : i2.val = i.val + 1 := by rw [hi2def]; rfl
    -- the next cash/hold values
    set cq1v : Std.I64 := if sq > cq then sq else cq with hcq1v
    set cp1v : Std.I64 := if sp > cp then sp else cp with hcp1v
    set hq1v : Std.I64 := if bq > hq then bq else hq with hhq1v
    set hp1v : Std.I64 := if bp > hp then bp else hp with hhp1v
    -- value equalities
    have hcq1_cp1 : cq1v.val = cp1v.val := by
      rw [hcq1v, hcp1v]
      by_cases h1 : sq > cq
      · rw [if_pos h1, if_pos (hcond_sell.mp h1), hsq_eq_sp]
      · rw [if_neg h1, if_neg (fun h => h1 (hcond_sell.mpr h)), hcq]
    have hhq1_hp1 : hq1v.val = hp1v.val - d.val := by
      rw [hhq1v, hhp1v]
      by_cases h1 : bq > hq
      · rw [if_pos h1, if_pos (hcond_buy.mp h1), hbq_val, hbp_val, hcq, hgq_gp]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (hcond_buy.mpr h)), hhq]
    -- next invariant
    -- value bounds used by several omega goals below
    have hp_le_cp : hp.val ≤ cp.val := hhp_hi
    have cp_le : cp.val ≤ 50000 * (i.val : Int) := by rw [← hcq]; exact hcq_hi
    have gp_lt : gp.val < 50000 := hp_hi
    have gp_ge : (1 : Int) ≤ gp.val := hp_lo'
    have fee_ge : (0 : Int) ≤ fee.val := hfee_lo
    have fee_lt : fee.val < 50000 := hfee_hi
    have hhp_lo' : (-50000 : Int) ≤ hp.val := hhp_lo
    -- value facts for the next state
    have hcq1v_val : cq1v.val = if sq > cq then sq.val else cq.val := by rw [hcq1v]; split <;> rfl
    have hcp1v_val : cp1v.val = if sp > cp then sp.val else cp.val := by rw [hcp1v]; split <;> rfl
    have hhq1v_val : hq1v.val = if bq > hq then bq.val else hq.val := by rw [hhq1v]; split <;> rfl
    have hhp1v_val : hp1v.val = if bp > hp then bp.val else hp.val := by rw [hhp1v]; split <;> rfl
    -- uniform bounds for the max-expressions, established by case analysis on the comparisons
    have hi2v : (i2.val : Int) = (i.val : Int) + 1 := by exact_mod_cast hi2_val
    -- cq1v.val = max(sq,cq); record both branches
    have hcq1v_cases : (sq > cq ∧ cq1v.val = sq.val) ∨ (¬ sq > cq ∧ cq1v.val = cq.val) := by
      rw [hcq1v]; split_ifs with h1 <;> first | exact Or.inl ⟨h1, rfl⟩ | exact Or.inr ⟨h1, rfl⟩
    have hcp1v_cases : (sp > cp ∧ cp1v.val = sp.val) ∨ (¬ sp > cp ∧ cp1v.val = cp.val) := by
      rw [hcp1v]; split_ifs with h1 <;> first | exact Or.inl ⟨h1, rfl⟩ | exact Or.inr ⟨h1, rfl⟩
    have hhq1v_cases : (bq > hq ∧ hq1v.val = bq.val) ∨ (¬ bq > hq ∧ hq1v.val = hq.val) := by
      rw [hhq1v]; split_ifs with h1 <;> first | exact Or.inl ⟨h1, rfl⟩ | exact Or.inr ⟨h1, rfl⟩
    have hhp1v_cases : (bp > hp ∧ hp1v.val = bp.val) ∨ (¬ bp > hp ∧ hp1v.val = hp.val) := by
      rw [hhp1v]; split_ifs with h1 <;> first | exact Or.inl ⟨h1, rfl⟩ | exact Or.inr ⟨h1, rfl⟩
    -- cq1v.val = max(sq,cq); record both branches
    have hcq1v_lo : cq1v.val ≥ cq.val := by
      rw [hcq1v]; split_ifs with h1
      · exact le_of_lt h1
      · exact le_refl cq.val
    have hcp1v_lo : cp1v.val ≥ cp.val := by
      rw [hcp1v]; split_ifs with h1
      · exact le_of_lt h1
      · exact le_refl cp.val
    have hq1v_le_cq : hq1v.val ≤ cq.val := by
      rw [hhq1v]; split
      · rw [hbq_v]; omega
      · exact hhq_hi
    have hp1v_le_cp : hp1v.val ≤ cp.val := by
      rw [hhp1v]; split
      · rw [hbp_v]; omega
      · exact hhp_hi
    have hnextInv : Inv cq1v hq1v cp1v hp1v i2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 0 ≤ cq1v.val
        exact le_trans hcq_lo hcq1v_lo
      · -- cq1v.val ≤ 50000 * i2.val
        rw [hi2v]
        rcases hcq1v_cases with ⟨hv, hvw⟩ | ⟨_, hvw⟩
        · rw [hvw, hsq_v]; omega
        · rw [hvw]; omega
      · -- -50000 ≤ hq1v.val
        rcases hhq1v_cases with ⟨hv, hvw⟩ | ⟨_, hvw⟩
        · rw [hvw, hbq_v]; omega
        · rw [hvw]; exact hhq_lo
      · -- hq1v.val ≤ cq1v.val, via hq1v ≤ cq ≤ cq1v
        exact le_trans hq1v_le_cq hcq1v_lo
      · -- 0 ≤ cp1v.val
        exact le_trans hcp_lo hcp1v_lo
      · -- cp1v.val ≤ 50000 * i2.val
        rw [hi2v]
        rcases hcp1v_cases with ⟨hv, hvw⟩ | ⟨_, hvw⟩
        · rw [hvw, hsp_v]; omega
        · rw [hvw]; omega
      · -- -50000 ≤ hp1v.val
        rcases hhp1v_cases with ⟨hv, hvw⟩ | ⟨_, hvw⟩
        · rw [hvw, hbp_v]; omega
        · rw [hvw]; exact hhp_lo
      · -- hp1v.val ≤ cp1v.val, via hp1v ≤ cp ≤ cp1v
        exact le_trans hp1v_le_cp hcp1v_lo
    -- next Rel
    have hnextRel : Rel d cq1v hq1v cp1v hp1v := ⟨hcq1_cp1, hhq1_hp1⟩
    -- apply ih: this is exactly the recursive equation at the next index `i2`.
    have key := ih n cq1v hq1v cp1v hp1v i2 hnp hnq hn50000 (by omega) hnextInv hnextRel
    -- reduce the current iteration on the goal side down to the recursive loop call.
    simp only [bind_ok, usize_add_one_ok i hinob]
    by_cases hs : sq > cq <;> by_cases hb : bq > hq
    · rw [if_pos hs, if_pos hb, if_pos (hcond_sell.mp hs), if_pos (hcond_buy.mp hb)]
      simp only [bind_ok, if_pos hs, if_pos hb]
      unfold max_profit_loop at key
      simp only [bind_ok, max_profit_loop.body.eq_1, hcq1v, hcp1v, hhq1v, hhp1v,
        if_pos hs, if_pos hb, if_pos (hcond_sell.mp hs), if_pos (hcond_buy.mp hb)] at key
      exact key
    · rw [if_pos hs, if_neg hb, if_pos (hcond_sell.mp hs), if_neg (fun h => hb (hcond_buy.mpr h))]
      simp only [bind_ok, if_pos hs, if_neg hb]
      unfold max_profit_loop at key
      simp only [bind_ok, max_profit_loop.body.eq_1, hcq1v, hcp1v, hhq1v, hhp1v,
        if_pos hs, if_neg hb, if_pos (hcond_sell.mp hs), if_neg (fun h => hb (hcond_buy.mpr h))] at key
      exact key
    · rw [if_neg hs, if_pos hb, if_neg (fun h => hs (hcond_sell.mpr h)), if_pos (hcond_buy.mp hb)]
      simp only [bind_ok, if_neg hs, if_pos hb]
      unfold max_profit_loop at key
      simp only [bind_ok, max_profit_loop.body.eq_1, hcq1v, hcp1v, hhq1v, hhp1v,
        if_neg hs, if_pos hb, if_neg (fun h => hs (hcond_sell.mpr h)), if_pos (hcond_buy.mp hb)] at key
      exact key
    · rw [if_neg hs, if_neg hb, if_neg (fun h => hs (hcond_sell.mpr h)), if_neg (fun h => hb (hcond_buy.mpr h))]
      simp only [bind_ok, if_neg hs, if_neg hb]
      unfold max_profit_loop at key
      simp only [bind_ok, max_profit_loop.body.eq_1, hcq1v, hcp1v, hhq1v, hhp1v,
        if_neg hs, if_neg hb, if_neg (fun h => hs (hcond_sell.mpr h)), if_neg (fun h => hb (hcond_buy.mpr h))] at key
      exact key

end Aegis.MaxProfit.Shift

end -- Aegis.MaxProfit.Shift

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-with-transaction-fee`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.MaxProfit (max_profit)

  namespace AegisSpec.MaxProfit

  theorem usize_val_inj {u1 u2 : Std.Usize} (h : u1.val = u2.val) : u1 = u2 :=
    UScalar.val_eq_imp_iff.mpr h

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
    intro q hq hqrel r r' hpr_hyp hq_hyp
    -- price bounds on q, from the shift relation and hshift
    have hqub : ∀ (j : Nat) (hj : j < q.val.length),
        1 ≤ (q.val.get ⟨j, hj⟩).val ∧ (q.val.get ⟨j, hj⟩).val < 50000 := by
      intro j hj
      have hj' : j < prices.val.length := by rw [← hq]; exact hj
      have := hqrel j hj
      have hs := hshift j hj'
      rw [this]
      exact ⟨hs.1, hs.2⟩
    -- the shift constant: any integer lies in the I64 range
    have hc_lo : (-50000 : ℤ) ≤ c := by
      have h0 := hshift 0 (by omega)
      have hp0 := hprices 0 (by omega)
      omega
    have hc_hi : c ≤ (50000 : ℤ) := by
      have h0 := hshift 0 (by omega)
      have hp0 := hprices 0 (by omega)
      omega
    have hb1 : IScalar.cMin IScalarTy.I64 ≤ c := by
      have : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
      rw [this]; omega
    have hb2 : c ≤ IScalar.cMax IScalarTy.I64 := by
      have : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
      rw [this]; omega
    set d : Std.I64 := Std.I64.ofInt c ⟨hb1, hb2⟩ with hd_def
    have hd_val : d.val = c := IScalar.ofInt_val_eq _
    -- indices into the first price
    have hlen0 : 0 < prices.val.length := by omega
    have hlen0q : 0 < q.val.length := by rw [hq]; omega
    set p0 : Std.I64 := prices.val.get ⟨0, hlen0⟩ with hp0
    set q0 : Std.I64 := q.val.get ⟨0, hlen0q⟩ with hq0
    -- unfold max_profit on both sides
    unfold max_profit at hpr_hyp hq_hyp
    -- reduce the `if n = 0` branch (false) and the index lookups
    have hidx_p : Slice.index_usize prices 0#usize = ok p0 :=
      Aegis.MaxProfit.Shift.index_usize_inbounds prices 0#usize (by simpa using hlen0)
    have hidx_q : Slice.index_usize q 0#usize = ok q0 :=
      Aegis.MaxProfit.Shift.index_usize_inbounds q 0#usize (by simpa using hlen0q)
    have hne : ¬ (prices.len = 0#usize) := by
      intro h
      have hval : prices.len.val = (0#usize).val := by rw [h]
      have hlen : prices.val.length = 0 := hval
      omega
    have hne_q : ¬ (q.len = 0#usize) := by
      intro h
      have hval : q.len.val = (0#usize).val := by rw [h]
      have hlen : q.val.length = 0 := hval
      omega
    simp only [if_neg hne] at hpr_hyp
    simp only [if_neg hne_q] at hq_hyp
    rw [hidx_p] at hpr_hyp
    rw [hidx_q] at hq_hyp
    simp only [bind_ok] at hpr_hyp hq_hyp
    -- hpr_hyp : max_profit_loop prices fee prices.len 0#i64 (-.p0) 1#usize = ok r
    -- hq_hyp  : max_profit_loop q     fee prices.len 0#i64 (-.q0) 1#usize = ok r'
    have hp0lo : 1 ≤ p0.val := (hprices 0 (by omega)).1
    have hp0hi : p0.val < 50000 := (hprices 0 (by omega)).2
    have hq0lo : 1 ≤ q0.val := (hqub 0 (by omega)).1
    have hq0hi : q0.val < 50000 := (hqub 0 (by omega)).2
    -- bounds for ofInt
    have hcmin : IScalar.cMin IScalarTy.I64 = -9223372036854775808 := rfl
    have hcmax : IScalar.cMax IScalarTy.I64 = 9223372036854775807 := rfl
    have hp0range : IScalar.cMin IScalarTy.I64 < p0.val ∧ p0.val < IScalar.cMax IScalarTy.I64 :=
      ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩
    have hq0range : IScalar.cMin IScalarTy.I64 < q0.val ∧ q0.val < IScalar.cMax IScalarTy.I64 :=
      ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩
    have hq0eq : q0.val = p0.val + c := by
      have := hqrel 0 hlen0q
      simpa [hq0, hp0] using this
    -- reduce the negated binds to explicit ofInt values
    have hnegp : -.p0 = ok (Std.I64.ofInt (-p0.val)
        ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩) := by
      rw [show -.p0 = IScalar.neg p0 from rfl]
      exact Aegis.MaxProfit.Shift.neg_eq_ok p0 hp0range
    have hnegq : -.q0 = ok (Std.I64.ofInt (-q0.val)
        ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩) := by
      rw [show -.q0 = IScalar.neg q0 from rfl]
      exact Aegis.MaxProfit.Shift.neg_eq_ok q0 hq0range
    rw [hnegp, bind_ok] at hpr_hyp
    rw [hnegq, bind_ok] at hq_hyp
    -- now the hold values are explicit ofInt's
    set h0p : Std.I64 := Std.I64.ofInt (-p0.val)
        ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩ with hh0p
    set h0q : Std.I64 := Std.I64.ofInt (-q0.val)
        ⟨by rw [hcmin]; omega, by rw [hcmax]; omega⟩ with hh0q
    have hh0p_val : h0p.val = -p0.val := Std.I64.ofInt_val_eq _
    have hh0q_val : h0q.val = -q0.val := Std.I64.ofInt_val_eq _
    -- build the invariant and relation at index 1
    have hInv : Aegis.MaxProfit.Shift.Inv (0#i64) h0q (0#i64) h0p 1#usize := by
      refine ⟨by simp, by simp, ?_, ?_, by simp, by simp, ?_, ?_⟩
      · show -50000 ≤ h0q.val; rw [hh0q_val]; omega
      · show h0q.val ≤ (0#i64).val; rw [show (0#i64).val = 0 from rfl, hh0q_val]; omega
      · show -50000 ≤ h0p.val; rw [hh0p_val]; omega
      · show h0p.val ≤ (0#i64).val; rw [show (0#i64).val = 0 from rfl, hh0p_val]; omega
    have hRel : Aegis.MaxProfit.Shift.Rel d (0#i64) h0q (0#i64) h0p := by
      refine ⟨by simp, ?_⟩
      show h0q.val = h0p.val - d.val
      rw [hh0p_val, hh0q_val, hd_val, hq0eq]; omega
    have hlen_eq : prices.len.val = prices.val.length := rfl
    -- convert hqrel to use d.val instead of c
    have hqrel_d : ∀ (i : Nat) (hi : i < q.val.length),
        (q.val.get ⟨i, hi⟩).val = (prices.val.get ⟨i, by omega⟩).val + d.val := by
      intro i hi; rw [hd_val]; exact hqrel i hi
    have key := Aegis.MaxProfit.Shift.loop_mirror prices q fee d hq hqrel_d hprices hqub
      hfee_lo hfee_hi (prices.val.length - 1) prices.len
      0#i64 h0q 0#i64 h0p 1#usize
      hlen_eq (by rw [hq]; rfl) hlen_le
      (by show (1#usize).val + (prices.val.length - 1) = prices.len.val; simp; omega)
      hInv hRel
    -- key : max_profit_loop q fee prices.len 0 h0q 1 = max_profit_loop prices fee prices.len 0 h0p 1
    have hqlen : q.len = prices.len :=
      usize_val_inj (show q.len.val = prices.len.val by
        show q.val.length = prices.val.length; exact hq)
    rw [hqlen] at hq_hyp
    have hkey : Aegis.MaxProfit.max_profit_loop q fee prices.len 0#i64 h0q 1#usize = ok r :=
      key.trans hpr_hyp
    rw [hq_hyp] at hkey
    rw [Result.ok.injEq] at hkey
    have h2 : r.val = r'.val := by rw [hkey]
    exact h2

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
