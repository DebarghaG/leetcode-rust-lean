import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_11` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Invariant

/-!
# Invariant lemmas for `Aegis.MaxProfit.max_profit_loop`

Low-level value facts about the Aeneas scalar/scalar-result operations, plus the
loop body step lemmas and the main invariant theorem.  These are used to prove
the specification properties `spec_3` / `spec_5` / `spec_11` of
`Aegis.MaxProfit.max_profit`.
-/

open Aeneas Aeneas.Std Result Aegis.MaxProfit

namespace Aegis.MaxProfit.Invariant

-- the pure BitVec fact
theorem bitvec_intFact (x : ℤ) (h0 : -2^63 ≤ x) (h1 : x ≤ 2^63 - 1) :
    ((x % 2^64).toNat : BitVec 64).toInt = x := by
  rw [BitVec.toInt]
  set m := (x % 2^64).toNat with hm
  have hpos : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg x (by norm_num)
  have hub : x % 2^64 < 2^64 := Int.emod_lt_of_pos x (by norm_num)
  have hmlt : m < 2^64 := by omega
  have hmtol : (m:ℤ) = x % 2^64 := by rw [hm]; omega
  have htn : ((m : BitVec 64)).toNat = m := by
    show (BitVec.ofNat 64 m).toNat = m
    rw [BitVec.toNat_ofNat]; omega
  rw [htn]
  have hxmod : x % 2^64 = x ∨ x % 2^64 = x + 2^64 := by
    rcases lt_or_ge x 0 with hx | hx
    · right; omega
    · left; omega
  rcases hxmod with h | h
  · have : (m:ℤ) = x := by omega
    split_ifs with hc
    · omega
    · exfalso; omega
  · have : (m:ℤ) = x + 2^64 := by omega
    split_ifs with hc
    · exfalso; omega
    · omega

theorem ofIntCore_val (x : ℤ) (h0 : -2^63 ≤ x) (h1 : x ≤ 2^63 - 1)
    (hbnd : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧
      x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    (Aeneas.Std.IScalar.ofIntCore x hbnd).bv.toInt = x := by
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hlt : (x % 2^64).toNat < 2^64 := by
    have ha := Int.emod_nonneg x (by norm_num : (2:ℤ)^64 ≠ 0)
    have hb := Int.emod_lt_of_pos x (by norm_num : (0:ℤ) < 2^64)
    omega
  have hmtol : ((x % 2^64).toNat : ℤ) = x % 2^64 := by omega
  have hrhs : (((x % 2^64).toNat : BitVec 64)).toNat = (x % 2^64).toNat := by
    show (BitVec.ofNat 64 ((x % 2^64).toNat)).toNat = (x % 2^64).toNat
    rw [BitVec.toNat_ofNat]
    omega
  have hbv : (Aeneas.Std.IScalar.ofIntCore x hbnd).bv
      = (⟨(x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat, by
          show (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
          rw [hnb]; omega⟩ : BitVec 64) := rfl
  have hbit : (Aeneas.Std.IScalar.ofIntCore x hbnd).bv
      = ((x % 2^64).toNat : BitVec 64) := by
    rw [hbv]
    apply BitVec.toNat_injective
    rw [hrhs]
    show (x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat = (x % 2^64).toNat
    rw [hnb]
  rw [hbit]
  exact bitvec_intFact x h0 h1

theorem sub_val_spec (a b : Std.I64) (h0 : -2^63 ≤ a.val - b.val) (h1 : a.val - b.val ≤ 2^63 - 1) :
    ∃ w : Std.I64, (a - b : Result Std.I64) = ok w ∧ w.val = a.val - b.val := by
  unfold Aeneas.Std.instHSubIScalarResult Aeneas.Std.IScalar.sub
  have heq : (a - b : Result Std.I64)
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (a.val - b.val) := rfl
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hbd : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val - b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hnb]
    norm_num
    exact ⟨by omega, by omega⟩
  have hbnd : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (a.val - b.val) ∧
      (a.val - b.val) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    rw [hnb]; norm_num; exact ⟨by omega, by omega⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val - b.val) hbnd, ?_, ?_⟩
  · show (a - b : Result Std.I64) = ok _
    rw [heq]
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hbd]
    rfl
  · exact ofIntCore_val (a.val - b.val) h0 h1 hbnd

theorem usize_succ_spec (i : Std.Usize) (h : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ w : Std.Usize, (i + 1#usize : Result Std.Usize) = ok w ∧ w.val = i.val + 1 := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
  have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  have hcb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i.val + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [hnb, decide_eq_true_eq]
    exact h
  refine ⟨⟨i.val + 1, ?_⟩, ?_, ?_⟩
  · show i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
    exact h
  · show (i + 1#usize : Result Std.Usize) = ok _
    show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (i.val + 1) = ok _
    unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · rfl

theorem index_usize_read {α} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Aeneas.Std.Slice.index_usize v i = ok (v.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  have key : v.val[i.val]? = some (v.val[i.val]) := List.getElem?_eq_getElem h
  show (match v.val[i.val]? with | none => fail _ | some x => ok x) = ok (v.val[i.val])
  rw [key]

/-- One in-bounds body step, case `p < min_price`. -/
theorem body_step_lt (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) (hlt : i < n) (p : Std.I64) (hp : Slice.index_usize prices i = ok p)
    (hcase : p < min_price) (w : Std.Usize) (hw : (i + 1#usize : Result Std.Usize) = ok w) :
    max_profit_loop.body prices n min_price best i
        = ok (ControlFlow.cont (p, best, w)) := by
  unfold max_profit_loop.body
  rw [hp]
  simp only [hlt, bind_ok, if_pos hcase, if_true, hw]
  rfl

/-- One in-bounds body step, case `¬ p < min_price`. -/
theorem body_step_ge (prices : Slice Std.I64) (n : Std.Usize) (min_price best : Std.I64)
    (i : Std.Usize) (hlt : i < n) (p : Std.I64) (hp : Slice.index_usize prices i = ok p)
    (hcase : ¬ p < min_price) (w : Std.Usize) (hw : (i + 1#usize : Result Std.Usize) = ok w)
    (q : Std.I64) (hq : (p - min_price : Result Std.I64) = ok q) :
    max_profit_loop.body prices n min_price best i
        = ok (ControlFlow.cont (min_price, max best q, w)) := by
  unfold max_profit_loop.body
  rw [hp]
  simp only [hlt, bind_ok, if_neg hcase, hq]
  rcases lt_or_ge best.val q.val with hltq | hgeq
  · have hmax : max best q = q := max_eq_right (by exact_mod_cast hltq.le)
    have hgt : q > best := by exact_mod_cast hltq
    rw [if_pos hgt, if_true]
    simp only [bind_ok, hw, hmax]
    rfl
  · have hmax : max best q = best := max_eq_left (by exact_mod_cast hgeq)
    have hnlt : ¬ (q > best) := by
      simp only [gt_iff_lt]; exact not_lt.mpr (by exact_mod_cast hgeq)
    rw [if_neg hnlt, if_true]
    simp only [bind_ok, hw, hmax]
    rfl

def Inv (prices : Slice Std.I64) (d : Nat) (mp st : Std.I64) : Prop :=
  (∀ j, j < d → mp.val ≤ ((prices.val.getD j (0#i64))).val) ∧
  (0 ≤ st.val) ∧
  (∀ a b, a < b → b < d → ((prices.val.getD b (0#i64))).val
      - ((prices.val.getD a (0#i64))).val ≤ st.val) ∧
  (0 ≤ mp.val)

/-- Bounds on the index value needed for the `usize_succ_spec` helper. -/
theorem usize_numBits_ge (n : Std.Usize) : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
  have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hnb]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- One-step unfolding of the well-founded loop, continuation case. -/
theorem max_profit_loop_step_cont (prices : Slice Std.I64) (n : Std.Usize)
    (mp st : Std.I64) (i : Std.Usize) (c : Std.I64 × Std.I64 × Std.Usize)
    (hc : max_profit_loop.body prices n mp st i = ok (ControlFlow.cont c)) :
    max_profit_loop prices n mp st i = max_profit_loop prices n c.1 c.2.1 c.2.2 := by
  conv_lhs => rw [max_profit_loop.eq_def]
  show Aeneas.Std.loop _ (mp, st, i) = _
  unfold Aeneas.Std.loop
  simp only [hc, bind_ok]
  exact (max_profit_loop.eq_def prices n c.1 c.2.1 c.2.2).symm

/-- One-step unfolding of the well-founded loop, done case. -/
theorem max_profit_loop_step_done (prices : Slice Std.I64) (n : Std.Usize)
    (mp st : Std.I64) (i : Std.Usize) (x : Std.I64)
    (hc : max_profit_loop.body prices n mp st i = ok (ControlFlow.done x)) :
    max_profit_loop prices n mp st i = ok x := by
  conv_lhs => rw [max_profit_loop.eq_def]
  show Aeneas.Std.loop _ (mp, st, i) = _
  unfold Aeneas.Std.loop
  simp only [hc, bind_ok]

/-- Main loop invariant theorem: running the loop from a state whose index value
    is `d ≤ n.val` and whose `(mp, st)` satisfy the invariant, it terminates with a
    final `(mp', best)` again satisfying the invariant at `n.val`. -/
theorem loop_spec (prices : Slice Std.I64) (n : Std.Usize) (hn : n.val = prices.val.length)
    (hn_ub : n.val ≤ 100000)
    (hpb : ∀ (j : Nat), j < n.val →
      0 ≤ (prices.val.getD j (0#i64)).val ∧ (prices.val.getD j (0#i64)).val ≤ 10000) :
    ∀ (k : Nat) (d : Nat) (mp st : Std.I64) (i : Std.Usize), i.val = d → d ≤ n.val →
      n.val - d ≤ k → Inv prices d mp st →
      ∃ mp' best : Std.I64, max_profit_loop prices n mp st i = ok best ∧
        Inv prices n.val mp' best := by
  intro k
  induction k with
  | zero =>
    -- n.val - d ≤ 0 and d ≤ n.val force d = n.val, so i = n: immediate terminate.
    intro d mp st i hi hd hkn hInv
    obtain ⟨hA, hC, hD, hmp0⟩ := hInv
    have hdn : d = n.val := by omega
    have hin : i.val = n.val := by omega
    have hnoti : ¬ (i < n) := by
      intro h
      have h1 : i.val < n.val := by exact_mod_cast h
      omega
    have hb : max_profit_loop.body prices n mp st i = ok (ControlFlow.done st) := by
      unfold max_profit_loop.body
      rw [if_neg hnoti]
    refine ⟨mp, st, ?_, ?_⟩
    · exact max_profit_loop_step_done prices n mp st i st hb
    · refine ⟨fun j hj => hA j (by omega), hC, fun a b hab hbd => hD a b hab (by omega), hmp0⟩
  | succ k ih =>
    intro d mp st i hi hd hkn hInv
    obtain ⟨hA, hC, hD, hmp0⟩ := hInv
    by_cases hlt : i < n
    · -- in-bounds step
      have hival : i.val < n.val := by
        rcases lt_iff_le_and_ne.mp hlt with ⟨hle, hne⟩; omega
      have hival' : i.val < prices.val.length := by rw [← hn]; exact hival
      -- read price at i
      have hpr : Slice.index_usize prices i = ok (prices.val[i.val]) :=
        index_usize_read prices i hival'
      -- successor index
      have hbits : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have hge := usize_numBits_ge n
        have h32 : (2:ℕ)^32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hge
        have hub : i.val + 1 ≤ n.val := by omega
        have : (100000:ℕ) < 2^32 := by norm_num
        omega
      obtain ⟨w, hw, hwval⟩ := usize_succ_spec i hbits
      set p : Std.I64 := prices.val[i.val] with hp_def
      have hcase : p < mp ∨ mp ≤ p := lt_or_ge p mp
      rcases hcase with hcase | hcase
      · -- new minimum is p
        have hbody := body_step_lt prices n mp st i hlt p hpr hcase w hw
        -- new invariant
        have hp0 : 0 ≤ p.val := by
          have := hpb i.val (by omega)
          have hge : prices.val.getD i.val (0#i64) = p := by
            rw [List.getD_eq_getElem prices.val (0#i64) (by omega), ← hp_def]
          have := (this.1)
          rw [hge] at this
          exact this
        have hInvNext : Inv prices (i.val + 1) p st := by
          refine ⟨?_, hC, ?_, hp0⟩
          · intro j hj
            have hge : prices.val.getD j (0#i64) = prices.val[j]'(by omega) := by
              exact List.getD_eq_getElem prices.val (0#i64) (by omega)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
            · -- j < i.val : use old bound and p < mp ≤ L[j]
              have hjA := hA j (by omega)
              rw [hge] at hjA ⊢
              have hpm : p.val < mp.val := by exact_mod_cast hcase
              omega
            · -- j = i.val : getD j 0 = prices.val[j] = p
              have hgej : prices.val.getD j (0#i64) = p := by
                have hjeq : prices.val[j]'(by omega) = p := by
                  have : j = i.val := hj'
                  subst this
                  rw [← hp_def]
                rw [List.getD_eq_getElem prices.val (0#i64) (by omega), hjeq]
              rw [hgej]
          · intro a b hab hb
            have hgea : prices.val.getD a (0#i64) = prices.val[a]'(by omega) :=
              List.getD_eq_getElem prices.val (0#i64) (by omega)
            have hgeb : prices.val.getD b (0#i64) = prices.val[b]'(by omega) :=
              List.getD_eq_getElem prices.val (0#i64) (by omega)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
            · exact hD a b hab (by omega)
            · -- b = i.val : pair (a, i.val), p ≤ L[a] so profit ≤ 0 ≤ st
              have hpa : p.val ≤ (prices.val[a]).val := by
                have h1 := hA a (by omega)
                rw [hgea] at h1
                have hpm : p.val < mp.val := by exact_mod_cast hcase
                omega
              have hbval : (prices.val.getD b (0#i64)) = p := by
                rw [hgeb]; subst hb'; rw [← hp_def]
              rw [hbval, hgea]
              omega
        -- recurse
        obtain ⟨mp', best, hloop, hInv'⟩ :=
          ih (i.val + 1) p st w hwval (by omega) (by omega) hInvNext
        refine ⟨mp', best, ?_, hInv'⟩
        rw [max_profit_loop_step_cont prices n mp st i (p, st, w) hbody]
        exact hloop
      · -- profit case, best (= st) may increase
        -- p ≥ mp, so profit = p - mp ≥ 0
        have hmple : mp.val ≤ p.val := by exact_mod_cast hcase
        have hdiff0 : -2^63 ≤ p.val - mp.val := by
          have h0 : (0:ℤ) ≤ (p.val : ℤ) - (mp.val : ℤ) := by
            have : (mp.val : ℤ) ≤ (p.val : ℤ) := by exact_mod_cast hmple
            omega
          omega
        have hpu : p.val ≤ 10000 := by
          have hpd := hpb i.val (by omega)
          have hge : prices.val.getD i.val (0#i64) = p := by
            rw [List.getD_eq_getElem prices.val (0#i64) (by omega), ← hp_def]
          have h2 := hpd.2
          rw [hge] at h2
          exact_mod_cast h2
        have hdiff1 : p.val - mp.val ≤ 2^63 - 1 := by omega
        obtain ⟨q, hq, hqval⟩ := sub_val_spec p mp hdiff0 hdiff1
        have hbody := body_step_ge prices n mp st i hlt p hpr (not_lt.mpr hcase) w hw q hq
        have hqnn : (0:ℤ) ≤ q.val := by rw [hqval]; omega
        have hmaxnn : (0:ℤ) ≤ (max st q).val := by
          rcases le_total st q with h | h
          · rw [max_eq_right h]; exact hqnn
          · rw [max_eq_left h]; exact hC
        -- new best = max st q
        have hInvNext : Inv prices (i.val + 1) mp (max st q) := by
          refine ⟨?_, hmaxnn, ?_, hmp0⟩
          · -- component A: mp ≤ getD j for j < i.val + 1
            intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
            · exact hA j (by omega)
            · -- j = i.val : getD j 0 = p ≥ mp
              have hgej : prices.val.getD j (0#i64) = p := by
                have hjeq : prices.val[j]'(by omega) = p := by
                  have : j = i.val := hj'
                  subst this
                  rw [← hp_def]
                rw [List.getD_eq_getElem prices.val (0#i64) (by omega), hjeq]
              rw [hgej]
              exact_mod_cast hcase
          · -- component D: pairs
            intro a b hab hb
            have hstmax : st.val ≤ (max st q).val := by
              exact_mod_cast le_max_left st q
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hb'
            · have := hD a b hab (by omega); omega
            · -- b = i.val : new pair (a, i.val)
              have hgea : prices.val.getD a (0#i64) = prices.val[a]'(by omega) :=
                List.getD_eq_getElem prices.val (0#i64) (by omega)
              have hma : mp.val ≤ (prices.val[a]).val := by
                have := hA a (by omega); rwa [hgea] at this
              have hbval : (prices.val.getD b (0#i64)) = p := by
                have hbeq : prices.val[b]'(by omega) = p := by
                  have hbj : b = i.val := hb'
                  subst hbj
                  rw [← hp_def]
                rw [List.getD_eq_getElem prices.val (0#i64) (by omega), hbeq]
              have hqmax : q.val ≤ (max st q).val := by
                exact_mod_cast le_max_right st q
              have hpval : p.val - mp.val = q.val := by rw [hqval]
              rw [hbval, List.getD_eq_getElem prices.val (0#i64) (by omega)]
              omega
        obtain ⟨mp', best, hloop, hInv'⟩ :=
          ih (i.val + 1) mp (max st q) w hwval (by omega) (by omega) hInvNext
        refine ⟨mp', best, ?_, hInv'⟩
        rw [max_profit_loop_step_cont prices n mp st i (mp, max st q, w) hbody]
        exact hloop
    · -- out of bounds: terminate
      have hd_eq : d = n.val := by
        have hni : n.val ≤ i.val := Nat.le_of_not_lt (fun h => hlt (by exact_mod_cast h))
        omega
      have hb : max_profit_loop.body prices n mp st i = ok (ControlFlow.done st) := by
        unfold max_profit_loop.body
        rw [if_neg hlt]
      refine ⟨mp, st, ?_, ?_⟩
      · exact max_profit_loop_step_done prices n mp st i st hb
      · refine ⟨fun j hj => hA j (by omega), hC, fun a b hab hbd => hD a b hab (by omega), hmp0⟩

end Aegis.MaxProfit.Invariant

end -- Aegis.MaxProfit.Invariant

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

 /-- Membership characterization of `pairProfits`: every profit is `l[j] - l[i]`
    with `i < j < l.length`. -/
  theorem pairProfits_mem (l : List Int) :
      ∀ x : Int, x ∈ pairProfits l → ∃ i j : Nat, i < j ∧ j < l.length ∧
        x = l[j]! - l[i]! := by
    induction l with
    | nil => intro x hx; simp [pairProfits] at hx
    | cons a rest ih =>
      intro x hx
      have hlen : (a :: rest).length = rest.length + 1 := rfl
      rw [pairProfits, List.mem_append] at hx
      rcases hx with hmap | hrec
      · rw [List.mem_map] at hmap
        obtain ⟨b, hb, hbd⟩ := hmap
        obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
        refine ⟨0, j.succ, Nat.succ_pos j, ?_, ?_⟩
        · rw [hlen]; exact Nat.succ_lt_succ_iff.mpr hj
        · have h1 : (a :: rest)[j.succ]! = rest[j]! := by
            rw [show j.succ = j + 1 from rfl, List.getElem!_cons_succ]
          have h2 : (a :: rest)[0]! = a := by simp
          rw [h1, h2]
          have hbj' : rest[j]! = b := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            simp [hbj]
          rw [hbj', ← hbd]
      · obtain ⟨i, j, hij, hjlen, heq⟩ := ih x hrec
        refine ⟨i.succ, j.succ, Nat.succ_lt_succ_iff.mpr hij, ?_, ?_⟩
        · rw [hlen]; exact Nat.succ_lt_succ_iff.mpr hjlen
        · have h1 : (a :: rest)[j.succ]! = rest[j]! := by
            rw [show j.succ = j + 1 from rfl, List.getElem!_cons_succ]
          have h2 : (a :: rest)[i.succ]! = rest[i]! := by
            rw [show i.succ = i + 1 from rfl, List.getElem!_cons_succ]
          rw [h1, h2, heq]

/-- If every element of `l` is at most `a` and `0 ≤ a`, then `foldr max 0 l ≤ a`. -/
theorem foldr_max_le {l : List Int} {a : Int} (ha : 0 ≤ a)
    (h : ∀ x ∈ l, x ≤ a) : l.foldr max 0 ≤ a := by
  induction l with
  | nil => simpa using ha
  | cons x xs ih =>
    rw [List.foldr_cons]
    refine max_le ?_ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    exact h x (List.mem_cons_self)

  /-- Whenever max_profit(prices) returns a result r, for every k with 1 <= k <= len(prices), r >= max({0} ∪ { prices[j] - prices[i] | 0 <= i < j < k }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_11 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, 1 ≤ k → k ≤ prices.val.length → bestProfit ((vals prices).take k) ≤ r.val := by
    intro r hmax k hk1 hk2
    have hn : (Slice.len prices).val = prices.val.length := rfl
    -- abbreviations
    set n := Slice.len prices with hn_def
    -- the min_price bound variable is the unpacked value of index_usize prices 0
    have hidx : Aeneas.Std.Slice.index_usize prices 0#usize
        = ok (prices.val[0]) :=
      Aegis.MaxProfit.Invariant.index_usize_read prices 0#usize (by
        have h0 : (0#usize : Std.Usize).val = 0 := rfl
        have : (0#usize : Std.Usize).val < prices.val.length := by rw [h0]; exact hlen
        exact this)
    -- unfold max_profit once
    have hn0 : n ≠ 0#usize := by
      intro h
      have : n.val = 0 := by rw [h]; rfl
      omega
    have hmp_unfold : Aegis.MaxProfit.max_profit prices
        = Aegis.MaxProfit.max_profit_loop prices n (prices.val[0]) 0#i64 1#usize := by
      unfold Aegis.MaxProfit.max_profit
      rw [if_neg hn0, hidx]
      simp only [bind_ok, hn_def]
    -- the loop result is ok r
    have hloop_r : Aegis.MaxProfit.max_profit_loop prices n (prices.val[0]) 0#i64 1#usize
        = ok r := by rw [← hmp_unfold]; exact hmax
    -- price bound hypothesis for loop_spec
    have hpb : ∀ (j : Nat), j < n.val →
        0 ≤ (prices.val.getD j (0#i64)).val ∧ (prices.val.getD j (0#i64)).val ≤ 10000 := by
      intro j hj
      have hjlen : j < prices.val.length := by rw [← hn]; exact hj
      have := hbound j hjlen
      have hge : prices.val.getD j (0#i64) = prices.val[j]'hjlen :=
        List.getD_eq_getElem prices.val (0#i64) hjlen
      rw [hge]; exact this
    -- the invariant at index 1
    have hInv1 : Aegis.MaxProfit.Invariant.Inv prices 1 (prices.val[0]) 0#i64 := by
      refine ⟨?_, le_refl 0, fun a b hab hbd => (by omega : False).elim, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hge : prices.val.getD 0 (0#i64) = prices.val[0]'(by omega) :=
          List.getD_eq_getElem prices.val (0#i64) (by omega)
        rw [hge]
      · exact (hbound 0 (by omega)).1
    -- apply loop_spec with fuel n.val - 1
    obtain ⟨mp', best, hloop_ok, hInv_n⟩ :=
      Aegis.MaxProfit.Invariant.loop_spec prices n hn (by rw [hn]; exact hlen_ub) hpb
        (n.val - 1) 1 (prices.val[0]) 0#i64 1#usize rfl (by omega) (by omega) hInv1
    -- uniqueness: best = r
    have hbest_r : best = r := by
      have heq : ok best = ok r := hloop_ok.symm.trans hloop_r
      exact Result.ok_injective heq
    -- convert Inv facts about best to r
    rw [hbest_r] at hInv_n
    obtain ⟨_, hC, hD, _⟩ := hInv_n
    -- 0 ≤ r.val
    have hr0 : 0 ≤ r.val := hC
    -- vals prices length equals prices.val.length
    have hvals_len : (vals prices).length = prices.val.length := by
      rw [vals, List.length_map]
    -- vals prices [m]! = prices.val[m].val for m < length
    have hval : ∀ (m : Nat) (hm : m < prices.val.length),
        (vals prices)[m]'(by rw [hvals_len]; exact hm) = (prices.val[m]'hm).val := by
      intro m hm
      exact List.getElem_map _
    -- bound on each pair profit
    have hle : ∀ x ∈ pairProfits ((vals prices).take k), x ≤ r.val := by
      intro x hx
      obtain ⟨i, j, hij, hjlen, heq⟩ := pairProfits_mem _ x hx
      -- (take k).length = k
      have htk : ((vals prices).take k).length = k := by
        rw [List.length_take, hvals_len]; omega
      rw [htk] at hjlen
      -- convert take-list getElem! to vals-list getElem!
      have htake : ∀ (m : Nat) (hm : m < k),
          ((vals prices).take k)[m]! = (vals prices)[m]'(by omega) := by
        intro m hm
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hm,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [heq, htake j hjlen, htake i (by omega : i < k)]
      -- now indices into vals prices, both < k ≤ length
      have hjpl : j < prices.val.length := by omega
      have hilpl : i < prices.val.length := by omega
      rw [hval j hjpl, hval i hilpl]
      -- j, i < k ≤ length = n.val
      have hjn : j < n.val := by rw [hn]; omega
      -- apply component D
      have hDj := hD i j hij hjn
      -- getD j 0 = prices.val[j].val, getD i 0 = prices.val[i].val
      have hgej : prices.val.getD j (0#i64) = prices.val[j]'hjn :=
        List.getD_eq_getElem prices.val (0#i64) hjn
      have hgei : prices.val.getD i (0#i64) = prices.val[i]'hilpl :=
        List.getD_eq_getElem prices.val (0#i64) hilpl
      rw [hgej, hgei] at hDj
      exact hDj
    exact foldr_max_le hr0 hle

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
