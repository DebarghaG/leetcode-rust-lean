import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_1` (best-time-to-buy-and-sell-stock-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Proof

open Aeneas Aeneas.Std Result
open Aegis.MaxProfit
open ControlFlow

open scoped ControlFlow

namespace AegisSpec.MaxProfit.ProofAux

def priceAt (prices : Slice Std.I64) (i : ℕ) : ℤ :=
  if h : i < prices.val.length then (prices.val.get ⟨i, h⟩).val else 0

/-- gain at index v: max(prices[v] - prices[v-1], 0). -/
def gain (prices : Slice Std.I64) (v : ℕ) : ℤ :=
  max (priceAt prices v - priceAt prices (v - 1)) 0

/-- tail sum of gains from index m up to (but not including) n. -/
def tailSum (prices : Slice Std.I64) (m n : ℕ) : ℤ :=
  (List.range (n - m)).foldl (fun acc k => acc + gain prices (m + k)) 0

/-- pull out the initial accumulator from a fold that adds a per-element value -/
theorem foldl_add_pull {α : Type} (l : List α) (init : ℤ)
    (g : α → ℤ) :
    l.foldl (fun acc k => acc + g k) init = init + l.foldl (fun acc k => acc + g k) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, List.foldl_cons]
    rw [ih (init := init + g a), ih (init := 0 + g a)]
    ring

theorem tailSum_succ (prices : Slice Std.I64) (m n : ℕ) :
    tailSum prices m n = if m < n then gain prices m + tailSum prices (m + 1) n else 0 := by
  unfold tailSum
  by_cases h : m < n
  · rw [if_pos h]
    have hpos : 0 < n - m := by omega
    obtain ⟨p, hp⟩ : ∃ p, n - m = p + 1 := ⟨n - m - 1, by omega⟩
    rw [hp, List.range_succ_eq_map, List.foldl_cons]
    rw [List.foldl_map]
    rw [foldl_add_pull]
    have hnp : n - (m + 1) = p := by omega
    rw [hnp]
    have he : (fun acc x => acc + gain prices (m + Nat.succ x))
        = (fun acc k => acc + gain prices (m + 1 + k)) := by
      funext acc x
      have : m + Nat.succ x = m + 1 + x := by omega
      rw [this]
    rw [he]
    simp
  · rw [if_neg h]
    have : n - m = 0 := by omega
    rw [this]
    rfl

/-- value of `ofIntCore` recovers the integer when in range. -/
theorem val_ofIntCore (x : ℤ) (hx : -2^(64-1) ≤ x ∧ x < 2^(64-1)) :
    ((IScalar.ofIntCore (ty := IScalarTy.I64) x hx : Std.I64)).val = x := by
  unfold IScalar.ofIntCore IScalar.val
  have hnb : IScalarTy.I64.numBits = 64 := by decide
  simp only [hnb]
  obtain ⟨h1, h2⟩ := hx
  have hpos : (0:ℤ) ≤ x % 2^64 := Int.emod_nonneg x (by norm_num)
  have hlt : x % 2^64 < 2^64 := Int.emod_lt_of_pos x (by norm_num)
  have hnat : (x % 2^64).toNat < 2^64 := by omega
  have key : (⟨(x % 2^64).toNat, hnat⟩ : BitVec 64) = BitVec.ofInt 64 x := by rfl
  show ((⟨(x % 2^64).toNat, hnat⟩ : BitVec 64)).toInt = x
  rw [key]
  exact BitVec.toInt_ofInt_eq_self (by norm_num) h1 h2

/-- generic bound check helper. -/
theorem check_bounds_I64_true (x : ℤ) (hx : -2^(64-1) ≤ x ∧ x < 2^(64-1)) :
    IScalar.check_bounds IScalarTy.I64 x = true := by
  unfold IScalar.check_bounds
  have hnb : IScalarTy.I64.numBits = 64 := by decide
  rw [hnb]
  simp only [show (64:ℕ)-1 = 63 from rfl]
  have h1 := hx.1
  have h2 := hx.2
  norm_num
  omega

/-- in-range addition of `Std.I64` succeeds as `ok`. -/
theorem add_eq_ok (a b : Std.I64) (hs : -2^(64-1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64-1)) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) hs) := by
  show IScalar.tryMk IScalarTy.I64 (a.val + b.val) = _
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [check_bounds_I64_true _ hs, dif_pos]
  rfl

/-- in-range subtraction of `Std.I64` succeeds as `ok`. -/
theorem sub_eq_ok (a b : Std.I64) (hs : -2^(64-1) ≤ a.val - b.val ∧ a.val - b.val < 2^(64-1)) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val) hs) := by
  show IScalar.tryMk IScalarTy.I64 (a.val - b.val) = _
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [check_bounds_I64_true _ hs, dif_pos]
  rfl

/-- `index_usize` succeeds when the index is in bounds. -/
theorem index_usize_eq_ok (prices : Slice Std.I64) (i : Std.Usize) (h : i.val < prices.val.length) :
    Slice.index_usize prices i = ok (prices.val.get ⟨i.val, h⟩) := by
  unfold Slice.index_usize
  have he : prices[i]? = some (prices.val.get ⟨i.val, h⟩) := by
    show (prices.val)[i.val]? = _
    rw [List.getElem?_eq_getElem (i := i.val) (h := h)]
    rfl
  rw [he]

/-- subtracting one from a `Usize` with `i ≥ 1` succeeds. -/
theorem usize_sub_one_ok (i : Std.Usize) (hi : 1 ≤ i.val) :
    ∃ j : Std.Usize, (i - 1#usize) = ok j ∧ j.val = i.val - 1 := by
  have key : i - 1#usize = if (i:ℕ) < ((1#usize : Std.Usize):ℕ) then fail _ else
      ok (BitVec.ofNat UScalarTy.Usize.numBits ((i:ℕ) - 1)#uscalar) := rfl
  rw [key]
  have hlt : ¬ ((i:ℕ) < ((1#usize : Std.Usize):ℕ)) := by
    show ¬ ((i:ℕ) < 1)
    omega
  rw [if_neg hlt]
  have hi1 : i.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
    have := UScalar.hmax i
    omega
  refine ⟨⟨_, _⟩, rfl, ?_⟩
  show (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1)).toNat = i.val - 1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hi1

/-- adding one to a `Usize` succeeds when the result is below `cMax`. -/
theorem usize_add_one_ok (i : Std.Usize) (hi : i.val + 1 < UScalar.cMax UScalarTy.Usize) :
    ∃ j : Std.Usize, (i + 1#usize) = ok j ∧ j.val = i.val + 1 := by
  have hcm : UScalar.cMax UScalarTy.Usize = 2^32 - 1 := by decide
  have hnb32 : 32 ≤ UScalarTy.Usize.numBits := by
    unfold UScalarTy.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  have hbnd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have : UScalar.cMax UScalarTy.Usize < 2 ^ UScalarTy.Usize.numBits := by
      rw [hcm]
      calc (2:ℕ)^32 - 1 < 2^32 := by omega
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnb32
    omega
  refine ⟨⟨i.val + 1, ?_⟩, ?_, rfl⟩
  · exact hbnd
  · show UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
      unfold UScalar.check_bounds; exact decide_eq_true_eq.mpr hbnd
    simp only [hcb, dif_pos]
    rfl

/-- One iteration of the loop body: when `i < n` and all bounds hold, the body
    succeeds with `cont (profit + gain i, i+1)`. -/
theorem body_step (prices : Slice Std.I64) (n : Std.Usize) (profit : Std.I64)
    (i : Std.Usize) (hin : i < n)
    (hi_len : i.val < prices.val.length) (hi1 : 1 ≤ i.val)
    (hi1_len : i.val - 1 < prices.val.length)
    (hadd : i.val + 1 < UScalar.cMax UScalarTy.Usize)
    (hpb : 0 ≤ profit.val ∧ profit.val + 10000 < 2^(64-1))
    (hbi : 0 ≤ (prices.val.get ⟨i.val, hi_len⟩).val ∧
        (prices.val.get ⟨i.val, hi_len⟩).val ≤ 10000)
    (hbi1 : 0 ≤ (prices.val.get ⟨i.val - 1, hi1_len⟩).val ∧
        (prices.val.get ⟨i.val - 1, hi1_len⟩).val ≤ 10000) :
    ∃ r : Std.I64, ∃ j : Std.Usize,
      max_profit_loop.body prices n profit i = ok (cont (r, j)) ∧
      r.val = profit.val + gain prices i.val ∧ j.val = i.val + 1 := by
  unfold max_profit_loop.body
  rw [if_pos hin]
  rw [index_usize_eq_ok prices i hi_len]
  obtain ⟨j2, hj2, hj2v⟩ := usize_sub_one_ok i hi1
  rw [hj2]
  simp only [bind_ok]
  rw [index_usize_eq_ok prices j2 (by rw [hj2v]; exact hi1_len)]
  simp only [bind_ok]
  obtain ⟨j4, hj4, hj4v⟩ := usize_add_one_ok i hadd
  rw [hj4]
  simp only [bind_ok]
  set ai := prices.val.get ⟨i.val, hi_len⟩ with hai
  set a1 := prices.val.get ⟨j2, by rw [hj2v]; exact hi1_len⟩ with ha1
  have hconv : a1.val = (prices.val.get ⟨i.val - 1, hi1_len⟩).val := by
    rw [ha1]
    have : (⟨j2.val, by rw [hj2v]; exact hi1_len⟩ : Fin prices.val.length)
        = ⟨i.val - 1, hi1_len⟩ := by
      apply Fin.ext; exact hj2v
    rw [this]
  have h2 : (2:ℤ)^(64-1) = 9223372036854775808 := by norm_num
  have hnb : IScalarTy.I64.numBits = 64 := by decide
  have hsub : ai - a1 = ok (IScalar.ofIntCore (ai.val - a1.val)
      ⟨by rw [hnb, h2]; have := hbi.1; have := hbi1.1; have := hbi.2; have := hbi1.2; rw [hconv]; omega,
       by rw [hnb, h2]; have := hbi.1; have := hbi1.1; have := hbi.2; have := hbi1.2; rw [hconv]; omega⟩) :=
    sub_eq_ok ai a1 _
  rw [hsub]
  simp only [bind_ok]
  set diff : Std.I64 := IScalar.ofIntCore (ai.val - a1.val) _ with hdiff
  have hdv : diff.val = ai.val - a1.val := val_ofIntCore _ _
  have hpi : priceAt prices i.val = ai.val := by
    unfold priceAt
    rw [dite_eq_left hi_len]
  have hpi1 : priceAt prices (i.val - 1) = a1.val := by
    unfold priceAt
    rw [dite_eq_left hi1_len, ← hconv]
  by_cases hcond : diff > 0#i64
  · rw [if_pos hcond]
    have hdlo : -10000 ≤ diff.val := by rw [hdv]; have := hbi.1; have := hbi1.1; omega
    have hdhi : diff.val ≤ 10000 := by rw [hdv]; have := hbi.2; have := hbi1.2; omega
    have hp0 : (0:ℤ) ≤ profit.val := hpb.1
    have hp1 : profit.val + 10000 < 2^(64-1) := hpb.2
    have hrange : -2^(64-1) ≤ profit.val + diff.val ∧ profit.val + diff.val < 2^(64-1) := by
      have hlo : -(2:ℤ)^(64-1) ≤ -100000 := by norm_num
      have hhi : (100000:ℤ) < 2^(64-1) := by norm_num
      constructor <;> omega
    have hrange_nb : -2^(IScalarTy.I64.numBits-1) ≤ profit.val + diff.val ∧
        profit.val + diff.val < 2^(IScalarTy.I64.numBits-1) := by
      rw [show IScalarTy.I64.numBits = 64 from by decide]; exact hrange
    have hadd_eq : profit + diff = ok (IScalar.ofIntCore (profit.val + diff.val) hrange_nb) :=
      add_eq_ok profit diff hrange
    rw [hadd_eq]
    simp only [bind_ok]
    refine ⟨IScalar.ofIntCore (profit.val + diff.val) hrange_nb, j4, rfl, ?_, hj4v⟩
    have hpos : (0:ℤ) < diff.val := by
      have := hcond; rw [hdiff] at this
      have hlt : (0:ℤ) < ai.val - a1.val := by simpa using this
      omega
    have hg : gain prices i.val = (ai.val - a1.val : ℤ) := by
      unfold gain
      rw [hpi, hpi1]
      rw [max_eq_left (by omega)]
    rw [hg, val_ofIntCore, hdv]
  · rw [if_neg hcond]
    simp only [bind_ok]
    refine ⟨profit, j4, rfl, ?_, hj4v⟩
    have hneg : diff.val ≤ 0 := by
      have := hcond; rw [hdiff] at this
      have hle : ai.val - a1.val ≤ 0 := by simpa using this
      omega
    have hgz : gain prices i.val = 0 := by
      unfold gain
      rw [hpi, hpi1]
      rw [max_eq_right (by omega)]
    rw [hgz]; simp

/-- The loop computes `profit + tailSum prices i n` when the index range is valid
    and the running total stays in range. -/
theorem loop_eq (prices : Slice Std.I64) (n : Std.Usize) :
    ∀ (k : ℕ) (profit : Std.I64) (i : Std.Usize),
      n.val = i.val + k →
      1 ≤ i.val →
      n.val ≤ prices.val.length →
      n.val ≤ 30000 →
      0 ≤ profit.val ∧
        profit.val + (↑(n.val - i.val) * 10000 : ℤ) ≤ 2^(64-1) - 1 →
      (∀ m (h : m < prices.val.length),
        0 ≤ (prices.val.get ⟨m, h⟩).val ∧ (prices.val.get ⟨m, h⟩).val ≤ 10000) →
      ∃ v : Std.I64, max_profit_loop prices profit n i = ok v ∧
        v.val = profit.val + tailSum prices i.val n.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro profit i hnk hi1 hn_len hn_hi hpb hval
    by_cases hlt : i.val < n.val
    · -- one iteration
      have hi_len : i.val < prices.val.length := by omega
      have hi1_len : i.val - 1 < prices.val.length := by omega
      have hadd : i.val + 1 < UScalar.cMax UScalarTy.Usize := by
        have hcm : UScalar.cMax UScalarTy.Usize = 2^32 - 1 := by decide
        have hln : i.val < n.val := hlt
        rw [hcm]; omega
      have hbi : 0 ≤ (prices.val.get ⟨i.val, hi_len⟩).val ∧
          (prices.val.get ⟨i.val, hi_len⟩).val ≤ 10000 := hval i.val hi_len
      have hbi1 : 0 ≤ (prices.val.get ⟨i.val - 1, hi1_len⟩).val ∧
          (prices.val.get ⟨i.val - 1, hi1_len⟩).val ≤ 10000 := hval (i.val - 1) hi1_len
      have hpb_body : 0 ≤ profit.val ∧ profit.val + 10000 < 2^(64-1) := by
        refine ⟨hpb.1, ?_⟩
        have hni : (↑(n.val - i.val) : ℤ) ≥ 1 := by
          have : 1 ≤ n.val - i.val := by omega
          exact_mod_cast this
        have := hpb.2
        nlinarith [hpb.2, hni]
      obtain ⟨r, j, hbody, hr, hj⟩ :=
        body_step prices n profit i hlt hi_len hi1 hi1_len hadd hpb_body hbi hbi1
      -- rewrite the body
      have hbody_eq : max_profit_loop prices profit n i
          = loop (fun (p, ii) => max_profit_loop.body prices n p ii) (r, j) := by
        show loop (fun x => match x with
          | (profit1, i1) => max_profit_loop.body prices n profit1 i1) (profit, i) = _
        conv_lhs => rw [loop.eq_def]
        simp only []
        rw [hbody]
        simp only [bind_ok]
      rw [hbody_eq]
      -- apply IH to (r, j) with gap k-1
      have hgap : n.val = j.val + (k - 1) := by omega
      have hjval : j.val = i.val + 1 := hj
      have hge : gain prices i.val ≤ 10000 := by
        unfold gain
        have h0 := hval i.val hi_len
        have h1 := hval (i.val - 1) hi1_len
        have hpi1 : priceAt prices (i.val - 1) = (prices.val.get ⟨i.val - 1, hi1_len⟩).val := by
          unfold priceAt; rw [dite_eq_left hi1_len]
        have hpi : priceAt prices i.val = (prices.val.get ⟨i.val, hi_len⟩).val := by
          unfold priceAt; rw [dite_eq_left hi_len]
        rw [hpi, hpi1]; omega
      have hgnn : (0:ℤ) ≤ gain prices i.val := by
        unfold gain; have := hval (i.val - 1) hi1_len
        have hpi1 : priceAt prices (i.val - 1) = (prices.val.get ⟨i.val - 1, hi1_len⟩).val := by
          unfold priceAt; rw [dite_eq_left hi1_len]
        have hpi : priceAt prices i.val = (prices.val.get ⟨i.val, hi_len⟩).val := by
          unfold priceAt; rw [dite_eq_left hi_len]
        rw [hpi, hpi1]; have := hval i.val hi_len; omega
      have hpr : 0 ≤ r.val ∧
          r.val + (↑(n.val - j.val) * 10000 : ℤ) ≤ 2^(64-1) - 1 := by
        refine ⟨?_, ?_⟩
        · rw [hr]; have := hpb.1; omega
        · rw [hr]
          -- n.val - i.val = (n.val - j.val) + 1, j.val = i.val + 1, i.val < n.val
          have hni : n.val - i.val = (n.val - j.val) + 1 := by omega
          have hcast : (↑(n.val - i.val) : ℤ) * 10000
              = (↑(n.val - j.val) : ℤ) * 10000 + 10000 := by
            rw [hni]; push_cast; ring
          have hpbn := hpb.2
          rw [hcast] at hpbn
          have := hge
          have := hgnn
          nlinarith [hpbn, hge, hgnn]
      have hj1 : 1 ≤ j.val := by rw [hjval]; omega
      obtain ⟨v, hv, hvval⟩ := ih (k - 1) (by omega) r j hgap hj1 hn_len hn_hi hpr hval
      refine ⟨v, hv, ?_⟩
      have hjsucc : tailSum prices i.val n.val
          = gain prices i.val + tailSum prices (i.val + 1) n.val := by
        rw [tailSum_succ, if_pos hlt]
      rw [hvval, hjval, hr, hjsucc]
      ring
    · -- i.val ≥ n.val: loop terminates immediately
      have hge : n.val ≤ i.val := by omega
      have hnotlt : ¬ (i < n) := by
        rw [not_lt]; exact_mod_cast hge
      have hbody : max_profit_loop.body prices n profit i = ok (done profit) := by
        unfold max_profit_loop.body
        rw [if_neg hnotlt]
      have hbody_eq : max_profit_loop prices profit n i = ok profit := by
        show loop (fun x => match x with
          | (profit1, i1) => max_profit_loop.body prices n profit1 i1) (profit, i) = _
        conv_lhs => rw [loop.eq_def]
        simp only []
        rw [hbody]
        simp only [bind_ok]
      rw [hbody_eq]
      refine ⟨profit, rfl, ?_⟩
      have htail : tailSum prices i.val n.val = 0 := by
        unfold tailSum
        have : n.val - i.val = 0 := by omega
        rw [this]
        simp
      rw [htail]; simp

/-- `tailSum prices 1 n` unfolds to the same foldl as the reference profit over
    `range (n-1)` with gain shifted by one. -/
theorem tailSum_one_eq_foldl (prices : Slice Std.I64) (n : ℕ) :
    tailSum prices 1 n = (List.range (n - 1)).foldl
      (fun acc k => acc + max (priceAt prices (k + 1) - priceAt prices k) 0) 0 := by
  unfold tailSum gain
  have hfun : (fun (acc : ℤ) (k : ℕ) => acc + max (priceAt prices (1 + k) - priceAt prices (1 + k - 1)) 0)
      = (fun acc k => acc + max (priceAt prices (k + 1) - priceAt prices k) 0) := by
    funext acc k
    have h1 : 1 + k = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]
  rw [hfun]

end AegisSpec.MaxProfit.ProofAux

end -- Aegis.MaxProfit.Proof

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-ii`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

open AegisSpec.MaxProfit.ProofAux

def priceAt (prices : Slice Std.I64) (i : ℕ) : ℤ :=
  if h : i < prices.val.length then (prices.val.get ⟨i, h⟩).val else 0

def refProfit (prices : Slice Std.I64) : ℤ :=
  (List.range (prices.val.length - 1)).foldl
    (fun acc k => acc + max (priceAt prices (k + 1) - priceAt prices k) 0) 0

def adjacentOK : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.2 ≤ q.1 ∧ adjacentOK (q :: rest)

def chainValid (prices : Slice Std.I64) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, p.1 ≤ p.2 ∧ p.2 < prices.val.length) ∧ adjacentOK ps

def chainProfit (prices : Slice Std.I64) (ps : List (ℕ × ℕ)) : ℤ :=
  (ps.map (fun p => priceAt prices p.2 - priceAt prices p.1)).sum

/-- Whenever max_profit(prices) returns a result r, r = sum over i from 1 to len(prices)-1 of max(prices[i] - prices[i-1], 0). When len(prices)=1 this is the empty sum and equals 0.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_1 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = refProfit prices := by
  intro r hr
  -- unfold the definition of max_profit
  unfold Aegis.MaxProfit.max_profit at hr
  set n : Std.Usize := Slice.len prices with hn
  -- relation between Slice.len and the underlying list length
  have hlen : n.val = prices.val.length := rfl
  -- bounds on the length
  have hn_len : n.val ≤ prices.val.length := hlen.symm.le
  have hn_hi30000 : n.val ≤ 30000 := by rw [hlen]; exact hlen_hi
  -- the invariant for the initial profit 0 and index 1
  have hinv : 0 ≤ (0#i64).val ∧
      (0#i64).val + (↑(n.val - (1#usize).val) * 10000 : ℤ) ≤ 2^(64-1) - 1 := by
    refine ⟨by simp, ?_⟩
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    rw [h1]
    have hge : n.val - 1 ≤ 29999 := by omega
    have hcast : (↑(n.val - 1) : ℤ) ≤ (29999 : ℤ) := by exact_mod_cast hge
    have hbig : (29999 : ℤ) * 10000 ≤ 2^(64-1) - 1 := by norm_num
    have hle : (↑(n.val - 1) : ℤ) * 10000 ≤ 29999 * 10000 := by nlinarith [hcast]
    have hz : ((0#i64 : Std.I64)).val = 0 := rfl
    rw [hz]
    omega
  -- priceAt bounds converted to get-form
  have hval : ∀ m (h : m < prices.val.length),
      0 ≤ (prices.val.get ⟨m, h⟩).val ∧ (prices.val.get ⟨m, h⟩).val ≤ 10000 := by
    intro m h
    have hb := hbounds m h
    have hpm : priceAt prices m = (prices.val.get ⟨m, h⟩).val := by
      unfold priceAt; rw [dite_eq_left h]
    rw [← hpm]; exact hb
  -- apply loop_eq
  obtain ⟨v, hv, hvval⟩ :=
    loop_eq prices n (n.val - 1) (0#i64) (1#usize)
      (by show n.val = (1:ℕ) + (n.val - 1); omega)
      (by rfl) hn_len hn_hi30000 hinv hval
  -- hv : loop ... = ok v ; hr : loop ... = ok r ; hence v = r
  have hvok : (ok v : Result Std.I64) = ok r := hv.symm.trans hr
  have hvr : v = r := by
    unfold Result at hvok
    exact Aeneas.Data.Coinductive.ret_inj.mp hvok
  subst hvr
  rw [hvval]
  have h0 : (0#i64).val = 0 := rfl
  have h1u : ((1#usize : Std.Usize).val : ℕ) = 1 := rfl
  rw [h0, zero_add, hlen, h1u]
  -- tailSum prices 1 len = refProfit
  rw [tailSum_one_eq_foldl]
  rfl

theorem spec_1_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = refProfit prices) := by
  sorry

/-- For every prices satisfying the preconditions, max_profit(prices) returns a result r; it does not fail, panic, or overflow.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_2 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∃ r, Aegis.MaxProfit.max_profit prices = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∃ r, Aegis.MaxProfit.max_profit prices = ok r) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, 0 <= r <= 10000 * (len(prices) - 1).
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_3 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      0 ≤ r.val ∧ r.val ≤ 10000 * ((prices.val.length : ℤ) - 1) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      0 ≤ r.val ∧ r.val ≤ 10000 * ((prices.val.length : ℤ) - 1)) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = 0 if and only if for every i with 0 <= i < len(prices)-1, prices[i+1] <= prices[i].
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_4 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      (r.val = 0 ↔ ∀ i, i + 1 < prices.val.length → priceAt prices (i + 1) ≤ priceAt prices i) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      (r.val = 0 ↔ ∀ i, i + 1 < prices.val.length → priceAt prices (i + 1) ≤ priceAt prices i)) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, r = prices[len(prices)-1] - prices[0].
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000; and for every i with 0 <= i < len(prices)-1, prices[i] <= prices[i+1]. -/
theorem spec_5 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hmono : ∀ i, i + 1 < prices.val.length → priceAt prices i ≤ priceAt prices (i + 1)) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      r.val = priceAt prices (prices.val.length - 1) - priceAt prices 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hmono : ∀ i, i + 1 < prices.val.length → priceAt prices i ≤ priceAt prices (i + 1)), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      r.val = priceAt prices (prices.val.length - 1) - priceAt prices 0) := by
  sorry

/-- Whenever max_profit(prices) returns r and max_profit(prices2) returns r2, we have r = r2.
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. Let c be an integer and let prices2 be the array of the same length with prices2[i] = prices[i] + c for every i. Assume that for every i, 0 <= prices2[i] <= 10000, so prices2 also satisfies the problem constraints. -/
theorem spec_6 (prices prices2 : Slice Std.I64) (c : ℤ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hshift : ∀ i, i < prices.val.length → priceAt prices2 i = priceAt prices i + c)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000) :
    ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r.val = r2.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (prices prices2 : Slice Std.I64) (c : ℤ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hshift : ∀ i, i < prices.val.length → priceAt prices2 i = priceAt prices i + c)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000), ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r.val = r2.val) := by
  sorry

/-- Whenever max_profit(prices) returns r and max_profit(prices2) returns r2, we have r2 = k * r.
  Preconditions: 1 <= len(prices) <= 30000; for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. Let k be a nonnegative integer and let prices2 be the array of the same length with prices2[i] = k * prices[i] for every i. Assume that for every i, 0 <= prices2[i] <= 10000, so prices2 also satisfies the problem constraints. -/
theorem spec_7 (prices prices2 : Slice Std.I64) (k : ℕ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hscale : ∀ i, i < prices.val.length → priceAt prices2 i = (k : ℤ) * priceAt prices i)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000) :
    ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r2.val = (k : ℤ) * r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (prices prices2 : Slice Std.I64) (k : ℕ)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000)
    (hlen2 : prices2.val.length = prices.val.length)
    (hscale : ∀ i, i < prices.val.length → priceAt prices2 i = (k : ℤ) * priceAt prices i)
    (hbounds2 : ∀ i, i < prices2.val.length → 0 ≤ priceAt prices2 i ∧ priceAt prices2 i ≤ 10000), ∀ r r2, Aegis.MaxProfit.max_profit prices = ok r →
      Aegis.MaxProfit.max_profit prices2 = ok r2 → r2.val = (k : ℤ) * r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, for every b and s with 0 <= b <= s < len(prices), prices[s] - prices[b] <= r.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_8 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ b s : ℕ, b ≤ s → s < prices.val.length →
        priceAt prices s - priceAt prices b ≤ r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ b s : ℕ, b ≤ s → s < prices.val.length →
        priceAt prices s - priceAt prices b ≤ r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, there exists a finite sequence of pairs (b_j, s_j) for j = 0, ..., m-1 with m >= 0 such that for every j, 0 <= b_j <= s_j < len(prices), for every j with 0 <= j < m-1 we have s_j <= b_{j+1}, and sum over j of (prices[s_j] - prices[b_j]) = r. The empty sequence m=0 has profit 0.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_9 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∃ ps : List (ℕ × ℕ), chainValid prices ps ∧ chainProfit prices ps = r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∃ ps : List (ℕ × ℕ), chainValid prices ps ∧ chainProfit prices ps = r.val) := by
  sorry

/-- Whenever max_profit(prices) returns a result r, for every finite sequence of pairs (b_j, s_j) for j = 0, ..., m-1 with m >= 0 satisfying for every j 0 <= b_j <= s_j < len(prices) and for every j with 0 <= j < m-1 s_j <= b_{j+1}, the total profit sum over j of (prices[s_j] - prices[b_j]) is at most r.
  Preconditions: 1 <= len(prices) <= 30000 and for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
theorem spec_10 (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ ps : List (ℕ × ℕ), chainValid prices ps → chainProfit prices ps ≤ r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (prices : Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
      ∀ ps : List (ℕ × ℕ), chainValid prices ps → chainProfit prices ps ≤ r.val) := by
  sorry

end AegisSpec.MaxProfit
