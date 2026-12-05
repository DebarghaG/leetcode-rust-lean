import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_6` (best-time-to-buy-and-sell-stock-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.MaxProfitValue

/-!
# Value lemma for `max_profit_loop`

We prove that `max_profit_loop prices profit n i` returns `ok v` where
`v = profit + partialProfit prices i n`, where `partialProfit` is a Nat-indexed
fold of the per-step gain `max(priceAt(i+k)-priceAt(i+k-1),0)`.
-/

open Aeneas Std Result

namespace Aegis.MaxProfit

/-! ### I64 arithmetic helper lemmas -/

/-- Round-trip: `ofIntCore` of a value's `val` recovers the element. -/
theorem ofIntCore_val_roundtrip (a : Std.I64)
    (h : (-2:ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ a.val ∧ a.val < (2:ℤ) ^ ((IScalarTy.I64).numBits - 1)) :
    IScalar.ofIntCore (ty := IScalarTy.I64) a.val h = a := by
  apply IScalar.val_eq_imp
  simp [IScalar.ofInt_val_eq]

/-- `ofIntCore` depends only on its integer value (proof irrelevance on the bounds). -/
theorem ofIntCore_congr {x y : ℤ}
    {hx : (-2:ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ x ∧ x < (2:ℤ) ^ ((IScalarTy.I64).numBits - 1)}
    {hy : (-2:ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ y ∧ y < (2:ℤ) ^ ((IScalarTy.I64).numBits - 1)}
    (hxy : x = y) :
    IScalar.ofIntCore (ty := IScalarTy.I64) x hx = IScalar.ofIntCore (ty := IScalarTy.I64) y hy := by
  subst hxy; rfl

/-- When the difference of two `Std.I64` values stays in range, the subtraction
    returns `ok` of the integer difference. -/
theorem i64_sub_ok (a b : Std.I64)
    (hlo : (-2 : ℤ) ^ (64 - 1) ≤ a.val - b.val) (hhi : a.val - b.val < (2 : ℤ) ^ (64 - 1)) :
    a - b = Result.ok (IScalar.ofIntCore (a.val - b.val) ⟨hlo, hhi⟩) := by
  show IScalar.sub a b = _
  unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt
  have hbound : IScalar.check_bounds IScalarTy.I64 (a.val - b.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  rw [dif_pos hbound]
  rfl

/-- The value of any `Std.I64` is below `2^63`. -/
theorem i64_val_lt (a : Std.I64) : a.val < (2 : ℤ) ^ (64 - 1) :=
  BitVec.toInt_lt (w := 64) (x := a.bv)

/-- The value of any `Std.I64` is at least `-2^63`. -/
theorem i64_ge_lo (a : Std.I64) : (-2 : ℤ) ^ (64 - 1) ≤ a.val :=
  BitVec.le_toInt (w := 64) a.bv

/-- When the sum of two `Std.I64` values stays in range, the addition
    returns `ok` of the integer sum. -/
theorem i64_add_ok (a b : Std.I64)
    (hlo : (-2 : ℤ) ^ (64 - 1) ≤ a.val + b.val) (hhi : a.val + b.val < (2 : ℤ) ^ (64 - 1)) :
    a + b = Result.ok (IScalar.ofIntCore (a.val + b.val) ⟨hlo, hhi⟩) := by
  show a.add b = _
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have hbound : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  rw [dif_pos hbound]
  rfl

def priceAt (prices : Aeneas.Std.Slice Std.I64) (i : ℕ) : ℤ :=
  if h : i < prices.val.length then (prices.val.get ⟨i, h⟩).val else 0

/-- Partial profit from index `i` up to `n`: sum of `max(priceAt(i+k)-priceAt(i+k-1),0)`
    for `k = 0 .. n-i-1`. -/
def partialProfit (prices : Aeneas.Std.Slice Std.I64) (i n : ℕ) : ℤ :=
  (List.range (n - i)).foldl
    (fun acc k => acc + max (priceAt prices (i + k) - priceAt prices (i + k - 1)) 0) 0

/-! ### Arithmetic helper lemmas on `Usize` -/

theorem uscalar_add_eq (x y : Aeneas.Std.Usize)
    (h : x.val + y.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    x + y = Result.ok (UScalar.ofNatCore (x.val + y.val) (by exact h)) := by
  show x.add y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (x.val + y.val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  rw [dif_pos hb]; rfl

theorem uscalar_sub_eq (x y : Aeneas.Std.Usize)
    (h : ¬ (x.val < y.val)) (hx : x.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ s, x - y = Result.ok s ∧ s.val = x.val - y.val := by
  refine ⟨Aeneas.Std.UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (x.val - y.val)), ?_, ?_⟩
  · show x.sub y = _
    unfold Aeneas.Std.UScalar.sub
    rw [if_neg h]
  · show (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (x.val - y.val)).toNat = x.val - y.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-! ### Indexing helper -/

theorem index_usize_eq (prices : Aeneas.Std.Slice Std.I64) (k : ℕ) (h : k < prices.val.length)
    (hb : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    Aeneas.Std.Slice.index_usize prices (UScalar.mk (BitVec.ofNat _ k)) =
      Aeneas.Std.Result.ok (prices.val.get ⟨k, h⟩) := by
  have hval : (↑(UScalar.mk (BitVec.ofNat (Aeneas.Std.UScalarTy.Usize.numBits) k)) : ℕ) = k := by
    rw [show (↑(UScalar.mk (BitVec.ofNat (Aeneas.Std.UScalarTy.Usize.numBits) k)) : ℕ)
          = (BitVec.ofNat (Aeneas.Std.UScalarTy.Usize.numBits) k).toNat from rfl,
          BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hb
  have hidx : (prices.val : List I64)[(↑(UScalar.mk (BitVec.ofNat (Aeneas.Std.UScalarTy.Usize.numBits) k)) : ℕ)]?
      = some (prices.val.get ⟨k, h⟩) := by
    rw [hval]
    exact List.getElem?_eq_getElem h
  have key : prices[(UScalar.mk (BitVec.ofNat (Aeneas.Std.UScalarTy.Usize.numBits) k))]?
      = some (prices.val.get ⟨k, h⟩) := hidx
  unfold Aeneas.Std.Slice.index_usize
  rw [key]

/-- `UScalar` equality from equality of values. -/
theorem uscalar_val_inj {a b : Std.Usize} (h : a.val = b.val) : a = b := by
  cases a with
  | mk av =>
    cases b with
    | mk bv =>
      have : av.toNat = bv.toNat := h
      rw [BitVec.toNat_inj.mp this]

/-- Any `Usize` equals the `BitVec.ofNat` of its value. -/
theorem uscalar_eq_ofNat (i : Std.Usize) :
    i = UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits i.val) := by
  cases i with
  | mk bv =>
    have hbv : bv = BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits bv.toNat := by
      have h1 : BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits bv.toNat
          = BitVec.setWidth Aeneas.Std.UScalarTy.Usize.numBits bv := by
        rw [BitVec.ofNat_toNat]
      rw [h1, BitVec.setWidth_eq]
    show UScalar.mk bv = UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits bv.toNat)
    rw [← hbv]

/-- Indexing at an arbitrary `Usize` whose value is `< len` succeeds. -/
theorem index_usize_eq_val (prices : Aeneas.Std.Slice Std.I64) (i : Std.Usize)
    (h : i.val < prices.val.length) :
    Aeneas.Std.Slice.index_usize prices i =
      Aeneas.Std.Result.ok (prices.val.get ⟨i.val, h⟩) := by
  have hb : i.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := BitVec.isLt i.bv
  have hbv : i.bv = BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits i.val := by
    have h1 : BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits i.val = BitVec.setWidth Aeneas.Std.UScalarTy.Usize.numBits i.bv := by
      rw [show i.val = i.bv.toNat from rfl, BitVec.ofNat_toNat]
    rw [h1]
    exact (BitVec.setWidth_eq i.bv).symm
  have heq : i = UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits i.val) := by
    cases i with
    | mk bv => rw [← hbv]
  have := index_usize_eq prices i.val h hb
  rw [← heq] at this
  exact this

/-! ### Loop unfolding -/

/-- One unfolding step of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (f : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop f x =
      (f x >>= fun r => match r with
          | ControlFlow.cont y => Aeneas.Std.loop f y
          | ControlFlow.done y => ok y) := by
  exact Aeneas.Std.loop.eq_1 f x

/-! ### Fold recurrence -/

theorem foldl_add_init {α : Type} (f : α → ℤ) (init : ℤ) (l : List α) :
    List.foldl (fun acc k => acc + f k) init l = init + List.foldl (fun acc k => acc + f k) 0 l := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), zero_add, ih (f a), ← add_assoc]

/-- Recurrence for `partialProfit` when stepping the start index from `i` to `i+1`. -/
theorem partialProfit_step (prices : Aeneas.Std.Slice Std.I64) (i n : ℕ) (hlt : i < n) :
    partialProfit prices i n =
      max (priceAt prices i - priceAt prices (i - 1)) 0
        + partialProfit prices (i + 1) n := by
  unfold partialProfit
  have hpos : 0 < n - i := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hn1 : n - (i + 1) = m := by omega
  rw [hm, hn1, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.succ_eq_add_one, Nat.add_zero, zero_add]
  rw [foldl_add_init]
  have hfun : (fun (acc : ℤ) (k : ℕ) => acc + max (priceAt prices (i + (k + 1)) - priceAt prices (i + (k + 1) - 1)) 0)
      = (fun (acc : ℤ) (k : ℕ) => acc + max (priceAt prices (i + 1 + k) - priceAt prices (i + 1 + k - 1)) 0) := by
    funext acc k
    have e1 : i + (k + 1) = i + 1 + k := by omega
    have e2 : i + (k + 1) - 1 = i + 1 + k - 1 := by omega
    rw [e1]
  rw [hfun]

/-! ### Loop unfolding -/

/-- Unfolding step of `max_profit_loop` as a plain equation. -/
theorem max_profit_loop_step (prices : Aeneas.Std.Slice Std.I64) (profit : Std.I64)
    (n : Std.Usize) (i : Std.Usize) :
    Aegis.MaxProfit.max_profit_loop prices profit n i =
      Aeneas.Std.loop
        (fun x : I64 × Usize =>
          match x with
          | (profit1, i1) => Aegis.MaxProfit.max_profit_loop.body prices n profit1 i1)
        (profit, i) := by
  rfl

/-- Value of the loop body when the index is in range, with price bounds ensuring
    the difference does not overflow. -/
theorem max_profit_loop_body_eq (prices : Aeneas.Std.Slice Std.I64) (n : Std.Usize)
    (profit : Std.I64) (i : Std.Usize) (hin : i.val < n.val) (hi1pos : 1 ≤ i.val)
    (hlen : n.val ≤ prices.val.length)
    (hlen_hi : prices.val.length ≤ 30000)
    (hp0 : 0 ≤ profit.val)
    (hp1 : profit.val ≤ (i.val : ℤ) * 10000)
    (ha : 0 ≤ priceAt prices i.val ∧ priceAt prices i.val ≤ 10000)
    (hb : 0 ≤ priceAt prices (i.val - 1) ∧ priceAt prices (i.val - 1) ≤ 10000) :
    ∃ (profit1 : Std.I64) (j : Std.Usize),
      j.val = i.val + 1 ∧
      Aegis.MaxProfit.max_profit_loop.body prices n profit i =
        ok (ControlFlow.cont (profit1, j)) ∧
        profit1.val =
          (profit.val : ℤ) + max (priceAt prices i.val - priceAt prices (i.val - 1)) 0 := by
  set one : Std.Usize := 1#usize with hone
  have honeval : one.val = 1 := rfl
  have hile : i.val < prices.val.length := _root_.lt_of_lt_of_le hin hlen
  -- index i
  have hidx_i : Aeneas.Std.Slice.index_usize prices i
      = ok (prices.val.get ⟨i.val, hile⟩) := index_usize_eq_val prices i hile
  have hiv : i.val = i.bv.toNat := rfl
  have hlti : i.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := BitVec.isLt i.bv
  have hnlt : n.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := BitVec.isLt n.bv
  have hval_i1 : (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val
      = i.val - 1 := by
    show (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1)).toNat = i.val - 1
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (_root_.lt_of_le_of_lt (Nat.sub_le _ _) hlti)
  have hval_i2 : (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val + 1))).val
      = i.val + 1 := by
    show (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val + 1)).toNat = i.val + 1
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- i - one
  have hi1 : i - one = ok (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))) := by
    obtain ⟨s, hs, hsval⟩ := uscalar_sub_eq i one (by rw [honeval]; omega) (BitVec.isLt i.bv)
    have hseq : s = UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1)) := by
      apply uscalar_val_inj
      show s.val = (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val
      rw [hval_i1, hsval, honeval]
    rw [hs, hseq]
  -- i + one
  have hbound_add : i.val + one.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    rw [honeval]; omega
  have hi2 : i + one = ok (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val + 1))) := by
    rw [uscalar_add_eq i one hbound_add]
    congr 1
    apply uscalar_val_inj
    have hlhs : (UScalar.ofNatCore (i.val + one.val) hbound_add).val = i.val + one.val := rfl
    rw [hlhs, hval_i2, honeval]
  -- index (i - one)
  have hidx_i1idx : (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val
      < prices.val.length := by
    rw [hval_i1]; exact _root_.lt_of_le_of_lt (Nat.sub_le _ _) (_root_.lt_of_lt_of_le hin hlen)
  have hidx_i1 : Aeneas.Std.Slice.index_usize prices
        (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1)))
      = ok (prices.val.get ⟨(UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val,
            hidx_i1idx⟩) :=
    index_usize_eq_val prices (UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1)))
      hidx_i1idx
  -- the two price values, as `priceAt`
  have hpa : priceAt prices i.val = (prices.val.get ⟨i.val, hile⟩).val := by
    unfold priceAt; rw [dif_pos hile]
  have hpb : priceAt prices (i.val - 1)
      = (prices.val.get ⟨(UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val,
            hidx_i1idx⟩).val := by
    unfold priceAt
    rw [dif_pos (_root_.lt_of_le_of_lt (Nat.sub_le _ _) (_root_.lt_of_lt_of_le hin hlen))]
    have hidxeq : (⟨i.val - 1, _root_.lt_of_le_of_lt (Nat.sub_le _ _)
          (_root_.lt_of_lt_of_le hin hlen)⟩ : Fin prices.val.length)
        = (⟨(UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val,
            hidx_i1idx⟩ : Fin prices.val.length) := Fin.ext hval_i1.symm
    rw [hidxeq]
  -- abstract the two price values
  set v1 : Std.I64 := prices.val.get ⟨i.val, hile⟩ with hv1
  set v2 : Std.I64 := prices.val.get
    ⟨(UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val - 1))).val, hidx_i1idx⟩
    with hv2
  have hpav1 : priceAt prices i.val = (v1).val := hpa
  have hpav2 : priceAt prices (i.val - 1) = (v2).val := hpb
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hv1lo : (0:ℤ) ≤ v1.val := by rw [hv1, ← hpav1]; exact ha0
  have hv1hi : v1.val ≤ 10000 := by rw [hv1, ← hpav1]; exact ha1
  have hv2lo : (0:ℤ) ≤ v2.val := by rw [hv2, ← hpav2]; exact hb0
  have hv2hi : v2.val ≤ 10000 := by rw [hv2, ← hpav2]; exact hb1
  have hpow_lo : (-2:ℤ) ^ ((IScalarTy.I64).numBits - 1) = -9223372036854775808 := by norm_num
  have hpow_hi : (2:ℤ) ^ ((IScalarTy.I64).numBits - 1) = 9223372036854775808 := by norm_num
  -- no-overflow for the difference
  have hdiff_lo : (-2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ v1.val - v2.val := by
    rw [hpow_lo]; omega
  have hdiff_hi : v1.val - v2.val < (2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) := by
    rw [hpow_hi]; omega
  -- the subtraction in the body equals ok of the difference
  have hsub_ok : v1 - v2
      = ok (IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val - v2.val) ⟨hdiff_lo, hdiff_hi⟩) :=
    i64_sub_ok v1 v2 hdiff_lo hdiff_hi
  -- the sum profit + diff stays in range
  have hpd : (IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val - v2.val) ⟨hdiff_lo, hdiff_hi⟩).val
      = v1.val - v2.val := IScalar.ofInt_val_eq _
  have hprofit_lt : profit.val < (9223372036854775808 : ℤ) := by
    have h := i64_val_lt profit
    have he : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    rwa [he] at h
  have hsum_lo : (-2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ profit.val
      + max (v1.val - v2.val) 0 := by
    rw [hpow_lo]
    rcases le_or_gt 0 (v1.val - v2.val) with hc | hc
    · rw [max_eq_left hc]; omega
    · rw [max_eq_right (_root_.le_of_lt hc)]; omega
  have hsum_hi : profit.val
      + max (v1.val - v2.val) 0 < (2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) := by
    rw [hpow_hi]
    have hiub : (i.val : ℤ) ≤ 30000 := by
      have : i.val ≤ n.val := _root_.le_of_lt hin
      have : n.val ≤ prices.val.length := hlen
      have : prices.val.length ≤ 30000 := hlen_hi
      omega
    have hmax_hi : max (v1.val - v2.val) 0 ≤ 10000 := by
      rcases le_or_gt 0 (v1.val - v2.val) with hc | hc
      · rw [max_eq_left hc]; omega
      · rw [max_eq_right (_root_.le_of_lt hc)]; norm_num
    have hmax_lo : (0:ℤ) ≤ max (v1.val - v2.val) 0 := le_max_right _ _
    omega
  refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64) (profit.val
      + max (v1.val - v2.val) 0) ⟨hsum_lo, hsum_hi⟩,
    UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits (i.val + 1)), hval_i2, ?body, ?val⟩
  case body =>
    unfold Aegis.MaxProfit.max_profit_loop.body
    have hif : (i < n) := hin
    rw [if_pos hif]
    rw [hidx_i, hi1]
    simp only [bind_ok]
    rw [hidx_i1, hi2]
    simp only [bind_ok]
    rw [hsub_ok]
    simp only [bind_ok]
    -- goal: ok (cont (if d > 0 then profit + d else ok profit, j)) =
    --        ok (cont (ofIntCore (profit + max (v1-v2) 0), j))
    set d : Std.I64 := IScalar.ofIntCore (ty := IScalarTy.I64) (v1.val - v2.val)
      ⟨hdiff_lo, hdiff_hi⟩ with hd
    have hdval : d.val = v1.val - v2.val := hpd
    by_cases hc : d > 0#i64
    · rw [if_pos hc]
      -- profit + d = ok (ofIntCore (profit.val + d.val) ...)
      have hadd_lo : (-2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) ≤ profit.val + d.val := by
        rw [hdval, hpow_lo]
        have := hdiff_lo; rw [hpow_lo] at this
        omega
      have hadd_hi : profit.val + d.val < (2 : ℤ) ^ ((IScalarTy.I64).numBits - 1) := by
        rw [hdval, hpow_hi]
        have := hdiff_hi; rw [hpow_hi] at this
        omega
      have hadd := i64_add_ok profit d hadd_lo hadd_hi
      rw [hadd]
      simp only [bind_ok]
      -- goal: cont (ofIntCore (profit.val+d.val) _, j) = cont (ofIntCore (profit.val+max) _, j)
      have hvaleq : profit.val + d.val = profit.val + max (v1.val - v2.val) 0 := by
        have hpos : (0:ℤ) < v1.val - v2.val := by
          have hd0 : (0:ℤ) < d.val := Int.lt_of_add_one_le hc
          omega
        rw [max_eq_left (_root_.le_of_lt hpos), hdval]
      rw [Result.ok.injEq]
      apply congrArg ControlFlow.cont
      congr 1
      exact ofIntCore_congr hvaleq
    · rw [if_neg hc]
      simp only [bind_ok]
      have hneg : ¬ (0:ℤ) < v1.val - v2.val := by
        intro hcontra; apply hc
        show d > 0#i64
        rw [hd]
        show d.val > 0#i64.val
        rw [hdval]
        simpa using hcontra
      have hmax0 : max (v1.val - v2.val) 0 = 0 := max_eq_right (le_of_not_gt hneg)
      -- target round-trip: ofIntCore (profit.val + max) = profit
      rw [Result.ok.injEq]
      apply congrArg ControlFlow.cont
      congr 1
      apply IScalar.val_eq_imp
      rw [IScalar.ofInt_val_eq]
      rw [hmax0, add_zero]
  case val =>
    show (IScalar.ofIntCore (profit.val
        + max (v1.val - v2.val) 0) _).val = _
    rw [IScalar.ofInt_val_eq]
    -- goal: profit.val + max (v1.val - v2.val) 0 =
    --        profit.val + max (priceAt i - priceAt (i-1)) 0
    congr 1
    rw [hpav1, hpav2]

/-! ### Value lemma -/

/-- Value lemma: by induction on `n.val - i.val`. -/
theorem max_profit_loop_val_aux (prices : Aeneas.Std.Slice Std.I64) (n : Std.Usize)
    (hlen : n.val ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000) :
    ∀ (d : ℕ) (profit : Std.I64) (i : Std.Usize),
      i.val ≤ n.val → n.val - i.val = d → 1 ≤ i.val → 0 ≤ profit.val →
      profit.val ≤ (i.val : ℤ) * 10000 →
      (∀ k, k < n.val → 0 ≤ priceAt prices k ∧ priceAt prices k ≤ 10000) →
      ∃ v : Std.I64, max_profit_loop prices profit n i = ok v ∧
        v.val = profit.val + partialProfit prices i.val n.val := by
  intro d
  induction d with
  | zero =>
    intro profit i hle hd hi1 hp0 hp1 hbounds
    -- i.val = n.val, base case
    have hineq : i.val = n.val := by omega
    have hpp : partialProfit prices i.val n.val = 0 := by
      unfold partialProfit
      rw [hineq]
      simp
    refine ⟨profit, ?_, ?_⟩
    · -- loop returns ok profit when i ≥ n
      rw [max_profit_loop_step]
      rw [loop_step]
      -- body at (profit,i): if i < n then ... else ok (done profit)
      have hif : ¬ (i.val < n.val) := by omega
      show (Aegis.MaxProfit.max_profit_loop.body prices n profit i) >>= _ = _
      unfold Aegis.MaxProfit.max_profit_loop.body
      rw [if_neg (by exact hif)]
      simp
    · rw [hpp, add_zero]
  | succ m ih =>
    intro profit i hle hd hi1 hp0 hp1 hbounds
    have hin : i.val < n.val := by omega
    -- price bounds at i and i-1
    have ha := hbounds i.val hin
    have hib : i.val - 1 < n.val := by omega
    have hb := hbounds (i.val - 1) hib
    -- body eq
    obtain ⟨profit1, j, hjval, hbodyeq, hprofitval⟩ :=
      max_profit_loop_body_eq prices n profit i hin hi1 hlen hlen_hi hp0 hp1 ha hb
    -- IH bounds
    have hjle : j.val ≤ n.val := by rw [hjval]; omega
    have hjd : n.val - j.val = m := by rw [hjval]; omega
    have hj1 : 1 ≤ j.val := by rw [hjval]; omega
    have hp1lo : (0:ℤ) ≤ profit1.val := by
      rw [hprofitval]
      have := ha.1; have := ha.2; have := hb.1; have := hb.2
      have hmax : (0:ℤ) ≤ max (priceAt prices i.val - priceAt prices (i.val - 1)) 0 :=
        le_max_right _ _
      omega
    have hp1hi : profit1.val ≤ (j.val : ℤ) * 10000 := by
      rw [hprofitval, hjval]
      have ha0 := ha.1; have ha1 := ha.2; have hb0 := hb.1; have hb1 := hb.2
      have hmax_hi : max (priceAt prices i.val - priceAt prices (i.val - 1)) 0 ≤ 10000 := by
        rcases le_or_gt 0 (priceAt prices i.val - priceAt prices (i.val - 1)) with hc | hc
        · rw [max_eq_left hc]; omega
        · rw [max_eq_right (_root_.le_of_lt hc)]; norm_num
      push_cast
      nlinarith [hp1]
    obtain ⟨v, hvloop, hvval⟩ := ih profit1 j hjle hjd hj1 hp1lo hp1hi hbounds
    refine ⟨v, ?_, ?_⟩
    · -- unfold one step and reduce
      rw [max_profit_loop_step, loop_step]
      show (Aegis.MaxProfit.max_profit_loop.body prices n profit i) >>= _ = _
      rw [hbodyeq]
      simp
      rw [← max_profit_loop_step]
      exact hvloop
    · rw [hvval, hprofitval]
      have hstep := partialProfit_step prices i.val n.val hin
      have hjv : j.val = i.val + 1 := hjval
      rw [hstep, hjv]
      ring

/-! ### Top-level equation and shift invariance -/

/-- `max_profit` returns `ok v` with `v.val = partialProfit prices 1 len`. -/
theorem max_profit_eq (prices : Aeneas.Std.Slice Std.I64)
    (hlen_lo : 1 ≤ prices.val.length) (hlen_hi : prices.val.length ≤ 30000)
    (hbounds : ∀ i, i < prices.val.length → 0 ≤ priceAt prices i ∧ priceAt prices i ≤ 10000) :
    ∃ v : Std.I64, Aegis.MaxProfit.max_profit prices = ok v ∧
      v.val = partialProfit prices 1 prices.val.length := by
  set n : Std.Usize :=
    UScalar.mk (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits prices.val.length) with hn
  have hbound : prices.val.length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h32 : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    have hge : (2:ℕ)^32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) h32
    omega
  have hnval : n.val = prices.val.length := by
    show (BitVec.ofNat Aeneas.Std.UScalarTy.Usize.numBits prices.val.length).toNat
      = prices.val.length
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hbound
  have hlen : n.val ≤ prices.val.length := _root_.le_of_eq hnval
  have honeval : (1#usize).val = 1 := rfl
  obtain ⟨v, hv, hvval⟩ :=
    max_profit_loop_val_aux prices n hlen hlen_hi (prices.val.length - 1) 0#i64 1#usize
      (by rw [hnval]; exact hlen_lo)
      (by show n.val - (1#usize).val = prices.val.length - 1; rw [hnval, honeval])
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hnval]; exact hbounds)
  have hlen_eq : Aeneas.Std.Slice.len prices = n := by
    apply uscalar_val_inj
    show (Aeneas.Std.Slice.len prices).val = n.val
    rw [hnval]
    rfl
  refine ⟨v, ?_, ?_⟩
  · show Aegis.MaxProfit.max_profit prices = _
    rw [← hv]
    show Aegis.MaxProfit.max_profit_loop prices 0#i64 (Aeneas.Std.Slice.len prices) 1#usize = _
    rw [hlen_eq]
  · rw [hvval, honeval, hnval]
    show (0#i64).val + partialProfit prices 1 prices.val.length = _
    simp

/-- Two folds of the same list with functions agreeing on every element are equal. -/
theorem foldl_congr {α : Type} (l : List α) (f g : ℤ → α → ℤ) (init : ℤ)
    (h : ∀ x ∈ l, ∀ a, f a x = g a x) :
    List.foldl f init l = List.foldl g init l := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    have hinit : f init a = g init a := h a List.mem_cons_self init
    have hf := ih (f init a) (fun x hx a => h x (List.mem_cons_of_mem _ hx) a)
    have hg := ih (g init a) (fun x hx a => h x (List.mem_cons_of_mem _ hx) a)
    show List.foldl f (f init a) t = List.foldl g (g init a) t
    rw [hinit, hg]

/-- `partialProfit` is invariant under adding a constant to all prices. -/
theorem partialProfit_shift (prices prices2 : Aeneas.Std.Slice Std.I64) (n : ℕ) (c : ℤ)
    (hn : n ≤ prices.val.length)
    (hshift : ∀ k, k < prices.val.length → priceAt prices2 k = priceAt prices k + c)
    (hlen : prices2.val.length = prices.val.length) :
    partialProfit prices2 1 n = partialProfit prices 1 n := by
  unfold partialProfit
  apply foldl_congr
  intro x hx a
  simp only [List.mem_range] at hx
  have h1 : 1 + x < prices.val.length := by omega
  have h2 : 1 + x - 1 < prices.val.length := by omega
  rw [hshift (1 + x) h1, hshift (1 + x - 1) h2]
  ring_nf

end Aegis.MaxProfit

end -- Aegis.MaxProfit.MaxProfitValue

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock-ii`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaxProfit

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
  sorry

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
  intro r r2 hr hr2
  obtain ⟨vr, hv, hvval⟩ :=
    Aegis.MaxProfit.max_profit_eq prices hlen_lo hlen_hi hbounds
  obtain ⟨vr2, hv2, hv2val⟩ :=
    Aegis.MaxProfit.max_profit_eq prices2
      (by rw [hlen2]; exact hlen_lo) (by rw [hlen2]; exact hlen_hi) hbounds2
  have hshift := Aegis.MaxProfit.partialProfit_shift prices prices2 prices.val.length c
    (le_refl _) hshift hlen2
  have hrv : r.val = vr.val := by
    have h : r = vr := by
      have heq : (ok r : Result Std.I64) = ok vr := hr.symm.trans hv
      simpa using heq
    rw [h]
  have hrv2 : r2.val = vr2.val := by
    have h : r2 = vr2 := by
      have heq : (ok r2 : Result Std.I64) = ok vr2 := hr2.symm.trans hv2
      simpa using heq
    rw [h]
  rw [hrv, hrv2, hvval, hv2val]
  rw [hlen2]
  exact hshift.symm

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
