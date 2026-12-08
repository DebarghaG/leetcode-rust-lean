import Aegis.MaxProfit.Code.Funs
import Aeneas

/-
Proof of `spec_4` (best-time-to-buy-and-sell-stock-ii).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Correctness

/-!
# Correctness helpers for `Aegis.MaxProfit.max_profit`

Reusable lemmas relating the generated loop to the integer `refProfit`
computation.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aeneas.Data.Coinductive

namespace Aegis.MaxProfit

/-- Value injectivity for the coinductive `Result` type: `ok a = ok b` forces
`a = b`. -/
theorem result_ok_injective {α : Type} (a b : α)
    (h : (ok a : Result α) = ok b) : a = b := by
  have key : ∀ (x : α),
      (ITree.fold (ITreeF.ret x : ITreeF RustEffect α (CoInd _)) : ITree RustEffect α).approx 1
        = ITreeF.ret x := fun x => rfl
  unfold Result.ok ITree.ret Result at h
  rw [CoInd.mk.injEq] at h
  have h1 := congrArg (fun f => f 1) h
  rw [key, key] at h1
  exact ITreeF.ret.inj h1

theorem loop_unfold {α β : Type} (F : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop F x = Aeneas.Std.bind (F x) (fun r => match r with
      | ControlFlow.cont a => Aeneas.Std.loop F a | ControlFlow.done b => ok b) := by
  rw [Aeneas.Std.loop]
  rfl

end Aegis.MaxProfit

namespace Aegis.MaxProfit.Correctness

/-- A foldl of a nonnegative step function over a range is nonnegative. -/
theorem foldl_range_nonneg (f : ℕ → ℤ) (L : ℕ) (hf : ∀ k, k < L → 0 ≤ f k) :
    0 ≤ List.foldl (fun acc k => acc + f k) 0 (List.range L) := by
  induction L with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hp : ∀ k, k < p → 0 ≤ f k := fun k hk => hf k (Nat.lt_succ_of_lt hk)
    have := ih hp
    have hfp : 0 ≤ f p := hf p (Nat.lt_succ_self p)
    omega

/-- A foldl of a nonnegative step function over a range vanishes iff every
summand vanishes. -/
theorem foldl_range_eq_zero_iff (f : ℕ → ℤ) (L : ℕ) (hf : ∀ k, 0 ≤ f k) :
    List.foldl (fun acc k => acc + f k) 0 (List.range L) = 0 ↔ ∀ k < L, f k = 0 := by
  induction L with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hfp : 0 ≤ f p := hf p
    have hnn : 0 ≤ List.foldl (fun acc k => acc + f k) 0 (List.range p) :=
      foldl_range_nonneg f p (fun k _ => hf k)
    constructor
    · intro h
      have hsub : List.foldl (fun acc k => acc + f k) 0 (List.range p) = 0 ∧ f p = 0 := by
        constructor <;> omega
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hk'
      · exact (ih).mp hsub.1 k hk'
      · rw [hk']; exact hsub.2
    · intro h
      have hsub : ∀ k < p, f k = 0 := fun k hk => h k (Nat.lt_succ_of_lt hk)
      rw [(ih).mpr hsub, h p (Nat.lt_succ_self p)]; simp

/-- Raw integer value of the entry at index `j` of the slice: the entry if
`j < length`, otherwise `0`. Mirrors `priceAt`. -/
def rawVal (prices : Slice Std.I64) (j : ℕ) : ℤ :=
  if h : j < prices.val.length then (prices.val.get ⟨j, h⟩).val else 0

/-- Future gains from index `i` up to (but not including) `n`:
sum over `j` from `i` to `n-1` of `max(rawVal j - rawVal (j-1), 0)`. -/
def FG (prices : Slice Std.I64) (i n : ℕ) : ℤ :=
  (List.range (n - i)).foldl
    (fun acc k => acc + max (rawVal prices (i + k) - rawVal prices (i + k - 1)) 0) 0

/-- Foldl over a mapped range reindexes the step function. -/
theorem foldl_map_range_shift (f : ℤ → ℕ → ℤ) (init : ℤ) (m : ℕ) :
    List.foldl f init ((List.range m).map (fun x => 1 + x))
      = List.foldl (fun acc k => f acc (k + 1)) init (List.range m) := by
  induction m with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [← ih]
    congr 1
    omega

/-- Foldl of an "add-to-accumulator" step is linear in the accumulator. -/
theorem foldl_add_linear (g : ℕ → ℤ) (init c : ℤ) (l : List ℕ) :
    List.foldl (fun acc k => acc + g k) (init + c) l
      = init + List.foldl (fun acc k => acc + g k) c l := by
  induction l generalizing init c with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    have h : init + c + g a = init + (c + g a) := by ring
    rw [h, ih init (c + g a)]

theorem FG_cons (prices : Slice Std.I64) (i n : ℕ) (hi : i < n) :
    FG prices i n =
      max (rawVal prices i - rawVal prices (i - 1)) 0 + FG prices (i + 1) n := by
  unfold FG
  have hlen : n - i = 1 + (n - (i + 1)) := by omega
  rw [hlen, List.range_add, List.foldl_append]
  have h1 : List.foldl (fun acc k => acc + max (rawVal prices (i + k) - rawVal prices (i + k - 1)) 0) 0
      (List.range 1) = max (rawVal prices i - rawVal prices (i - 1)) 0 := by
    simp [List.range_one]
  rw [h1]
  rw [foldl_map_range_shift]
  simp only [show ∀ k : ℕ, i + 1 + k = i + (k + 1) from fun k => by ring]
  -- now both folds use the same step function; relate via linearity
  have := foldl_add_linear
    (fun k => max (rawVal prices (i + (k + 1)) - rawVal prices (i + (k + 1) - 1)) 0)
    (max (rawVal prices i - rawVal prices (i - 1)) 0) 0 (List.range (n - (i + 1)))
  simpa using this

/-! ### Arithmetic bridge lemmas -/

/-- The `Usize` type on the target platform has at least 32 bits. -/
theorem usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl]
  rcases System.Platform.numBits_eq with h | h <;> omega

/-- `IScalar` `tryMk` succeeds when the value fits in the range. -/
theorem iscalar_tryMk_ok (ty : IScalarTy) (m : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ m ∧ m < 2 ^ (ty.numBits - 1)) :
    IScalar.tryMk ty m = ok (IScalar.ofIntCore m h) := by
  unfold IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
  have hb : decide (-2 ^ (ty.numBits - 1) ≤ m ∧ m < 2 ^ (ty.numBits - 1)) = true := by
    simp [h]
  simp only [hb, _root_.dite_true]
  rfl

/-- `IScalar` subtraction succeeds when the difference fits in 64 bits. -/
theorem iscalar_sub_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val - b.val ∧ a.val - b.val < 2 ^ (64 - 1)) :
    a - b = ok (IScalar.ofIntCore (a.val - b.val) h) := by
  show IScalar.sub a b = _
  exact iscalar_tryMk_ok _ _ h

/-- `IScalar` addition succeeds when the sum fits in 64 bits. -/
theorem iscalar_add_ok (a b : Std.I64)
    (h : -2 ^ (64 - 1) ≤ a.val + b.val ∧ a.val + b.val < 2 ^ (64 - 1)) :
    a + b = ok (IScalar.ofIntCore (a.val + b.val) h) := by
  show IScalar.add a b = _
  exact iscalar_tryMk_ok _ _ h

/-- `UScalar` `tryMk` succeeds when the value fits. -/
theorem usize_tryMk_ok (ty : UScalarTy) (m : ℕ) (h : m < 2 ^ ty.numBits) :
    UScalar.tryMk ty m = ok (UScalar.ofNatCore m h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hb : decide (m < 2 ^ ty.numBits) = true := by simp [h]
  simp only [hb, _root_.dite_true]
  rfl

/-- `UScalar` addition succeeds when the sum fits in `numBits` bits. -/
theorem usize_add_ok (x y : Std.Usize)
    (h : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.add x y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  unfold UScalar.add
  exact usize_tryMk_ok _ _ h

/-- `UScalar` subtraction by one succeeds when the value is at least one, and
the result value is `i.val - 1`. -/
theorem usize_sub_one_ok (i : Std.Usize) (hi : 1 ≤ i.val) :
    i - 1#usize = ok (UScalar.ofNatCore (i.val - 1)
      (by have := UScalar.hmax i
          calc i.val - 1 ≤ i.val := Nat.sub_le _ _
            _ < 2 ^ UScalarTy.Usize.numBits := this)) := by
  show UScalar.sub i (1#usize) = _
  unfold UScalar.sub
  have hcond : ¬ ((i.val : ℕ) < ((1#usize : Std.Usize).val : ℕ)) := by
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    rw [h1]; omega
  rw [if_neg hcond]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hb := UScalar.hmax i
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  show (i.val - (1#usize).val) % 2 ^ UScalarTy.Usize.numBits = i.val - 1
  rw [h1]
  have hlt : i.val - 1 < 2 ^ UScalarTy.Usize.numBits :=
    lt_of_le_of_lt (Nat.sub_le _ _) hb
  exact Nat.mod_eq_of_lt hlt

/-- Reading a valid index via `index_usize` succeeds. -/
theorem index_usize_ok (prices : Slice Std.I64) (j : Std.Usize)
    (hj : j.val < prices.val.length) :
    prices.index_usize j = ok (prices.val.get ⟨j.val, hj⟩) := by
  unfold Slice.index_usize
  have heq : prices.val[j.val]? = some (prices.val.get ⟨j.val, hj⟩) :=
    (List.getElem_eq_iff hj).mp rfl
  match h : prices.val[j.val]? with
  | none => rw [h] at heq; exact absurd heq (by simp)
  | some x =>
    have : some x = some (prices.val.get ⟨j.val, hj⟩) := by rw [← h, ← heq]
    injection this with hx; rw [hx]

/-- Base case: when the index is already past the bound, the loop returns the
accumulated profit. -/
theorem max_profit_loop_done (prices : Slice Std.I64) (p : Std.I64) (n i : Std.Usize)
    (h : ¬ (i < n)) : Aegis.MaxProfit.max_profit_loop prices p n i = ok p := by
  rw [Aegis.MaxProfit.max_profit_loop, loop_unfold]
  show Aeneas.Std.bind (Aegis.MaxProfit.max_profit_loop.body prices n p i) _ = ok p
  unfold Aegis.MaxProfit.max_profit_loop.body
  rw [if_neg h]
  exact Std.pure_bind (done p) _

/-- `FG` vanishes when the start already reaches the end. -/
theorem FG_zero (prices : Slice Std.I64) (n : ℕ) : FG prices n n = 0 := by
  unfold FG
  simp

/-- `rawVal` agrees with the specification's `priceAt` on in-range indices:
both are defined identically. -/
theorem rawVal_eq (prices : Slice Std.I64) (j : ℕ) :
    rawVal prices j = if h : j < prices.val.length then (prices.val.get ⟨j, h⟩).val else 0 :=
  rfl

/-- Main value computation: the loop computes `profit + FG prices i n`, by
strong induction on the number of remaining iterations. -/
theorem max_profit_loop_val (prices : Slice Std.I64) (n : Std.Usize)
    (hnlen : n.val = prices.val.length)
    (hub : n.val ≤ 30000)
    (hraw : ∀ j, j < prices.val.length → 0 ≤ rawVal prices j ∧ rawVal prices j ≤ 10000) :
    ∀ m : ℕ, ∀ (i : Std.Usize) (p : Std.I64),
      n.val - i.val = m → 1 ≤ i.val → i < n →
      0 ≤ p.val → p.val ≤ 10000 * i.val →
      i.val + 1 < 2 ^ UScalarTy.Usize.numBits →
      ∃ r : Std.I64, Aegis.MaxProfit.max_profit_loop prices p n i = ok r ∧
        r.val = p.val + FG prices i.val n.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i p hm hi1 hin hp0 hpb hib
    by_cases hcase : i < n
    · -- step
      have hi_len : i.val < prices.val.length := by rw [← hnlen]; exact (UScalar.lt_equiv i n).mp hcase
      have hi1_len : i.val - 1 < prices.val.length := by omega
      -- integer values read this iteration
      have hval_i : (prices.val.get ⟨i.val, hi_len⟩).val = rawVal prices i.val := by
        unfold rawVal; simp only [hi_len, dif_pos]
      have hval_im1 : (prices.val.get ⟨i.val - 1, hi1_len⟩).val = rawVal prices (i.val - 1) := by
        unfold rawVal; simp only [hi1_len, dif_pos]
      -- bounds on the two entries
      obtain ⟨hlo_i, hhi_i⟩ := hraw i.val hi_len
      rw [← hval_i] at hlo_i hhi_i
      obtain ⟨hlo_im1, hhi_im1⟩ := hraw (i.val - 1) hi1_len
      rw [← hval_im1] at hlo_im1 hhi_im1
      -- the difference value
      set dv : ℤ := rawVal prices i.val - rawVal prices (i.val - 1) with hdv
      -- success of each operation
      have ei : prices.index_usize i = ok (prices.val.get ⟨i.val, hi_len⟩) :=
        index_usize_ok prices i hi_len
      have esub : i - 1#usize = ok (UScalar.ofNatCore (i.val - 1)
        (by have := UScalar.hmax i
            calc i.val - 1 ≤ i.val := Nat.sub_le _ _
              _ < 2 ^ UScalarTy.Usize.numBits := this)) := usize_sub_one_ok i hi1
      have hv_nc : (UScalar.ofNatCore (i.val - 1)
          (by have := UScalar.hmax i
              calc i.val - 1 ≤ i.val := Nat.sub_le _ _
                _ < 2 ^ UScalarTy.Usize.numBits := this)).val = i.val - 1 := rfl
      have ei3 : prices.index_usize
            (UScalar.ofNatCore (i.val - 1)
              (by have := UScalar.hmax i
                  calc i.val - 1 ≤ i.val := Nat.sub_le _ _
                    _ < 2 ^ UScalarTy.Usize.numBits := this)) =
          ok (prices.val.get ⟨i.val - 1, hi1_len⟩) := by
        exact index_usize_ok prices _ (by rw [hv_nc]; exact hi1_len)
      -- subtraction i1 - i3 succeeds (value equals dv since rawVal = get.val here)
      have hsubd : (prices.val.get ⟨i.val, hi_len⟩ : Std.I64) -
          (prices.val.get ⟨i.val - 1, hi1_len⟩) =
          ok (IScalar.ofIntCore ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
              (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val)
            (by
              have hlo := hlo_i; have hhi := hhi_i
              have hlo' := hlo_im1; have hhi' := hhi_im1
              show -2 ^ (64 - 1) ≤ _ ∧ _ < 2 ^ (64 - 1)
              have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
              rw [show (64 - 1 : ℕ) = 63 from rfl, e2]
              constructor <;> omega)) :=
        iscalar_sub_ok _ _ (by
          have hlo := hlo_i; have hhi := hhi_i
          have hlo' := hlo_im1; have hhi' := hhi_im1
          show -2 ^ (64 - 1) ≤ _ ∧ _ < 2 ^ (64 - 1)
          have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          rw [show (64 - 1 : ℕ) = 63 from rfl, e2]
          constructor <;> omega)
      have hdv_eq : (prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
          (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val = dv := by
        rw [hdv, hval_i, hval_im1]
      -- addition profit + diff succeeds when dv > 0
      have haddp : p.val + dv < 2 ^ (64 - 1) ∧ -2 ^ (64 - 1) ≤ p.val + dv := by
        have hlo := hlo_i; have hhi := hhi_i
        have hlo' := hlo_im1; have hhi' := hhi_im1
        have hdvval : dv = (prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
            (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val := by rw [hdv, hval_i, hval_im1]
        have hbnd : i.val ≤ 30000 := by omega
        show p.val + dv < 2 ^ (64 - 1) ∧ -2 ^ (64 - 1) ≤ p.val + dv
        have e1 : (2:ℤ) ^ 32 = 4294967296 := by norm_num
        have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [show (64 - 1 : ℕ) = 63 from rfl, e2]
        have hpb' : p.val ≤ 10000 * i.val := hpb
        rw [hdvval]
        constructor <;> omega
      -- the index increment succeeds
      have haddi : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1)
        (by exact hib)) := usize_add_ok i (1#usize) hib
      -- bounds on dv itself (difference of two in-range entries)
      have hdvbd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ dv ∧ dv < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hdvval : dv = (prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
            (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val := by rw [hdv, hval_i, hval_im1]
        rw [hdvval]
        have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl, e2]
        constructor <;> omega
      -- new profit: p + max(dv, 0), as an explicit scalar
      have hPval : -2 ^ (IScalarTy.I64.numBits - 1) ≤ p.val + (if dv > 0#i64 then dv else 0) ∧
          p.val + (if dv > 0#i64 then dv else 0) < 2 ^ (IScalarTy.I64.numBits - 1) := by
        have hp := hp0
        have hpb' : p.val ≤ 10000 * i.val := hpb
        have hbnd : i.val ≤ 30000 := by omega
        have hdvval : dv = (prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
            (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val := by rw [hdv, hval_i, hval_im1]
        have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl, e2, hdvval]
        split_ifs with h <;>
          (have := hlo_i; have := hhi_i; have := hlo_im1; have := hhi_im1; omega)
      set P : Std.I64 := IScalar.ofIntCore (p.val + (if dv > 0#i64 then dv else 0)) hPval
        with hPdef
      -- the continuation index after this iteration
      set j : Std.Usize := UScalar.ofNatCore (i.val + 1)
        (by exact hib) with hjdef
      have hjval : j.val = i.val + 1 := rfl
      -- the body computes one step, landing on (P, j)
      have hbody : Aegis.MaxProfit.max_profit_loop prices p n i
          = Aegis.MaxProfit.max_profit_loop prices P n j := by
        rw [Aegis.MaxProfit.max_profit_loop, Aegis.MaxProfit.max_profit_loop, loop_unfold,
          loop_unfold]
        show Aeneas.Std.bind (Aegis.MaxProfit.max_profit_loop.body prices n p i) _ = _
        unfold Aegis.MaxProfit.max_profit_loop.body
        rw [if_pos hcase]
        -- collapse the bind chain on the left
        rw [ei, Std.pure_bind, esub, Std.pure_bind, ei3, Std.pure_bind, hsubd, Std.pure_bind]
        -- rewrite the index increment
        rw [haddi]
        -- collapse inner bind and reduce the outer structure
        simp only [Std.pure_bind]
        -- the gain condition equals `dv > 0`
        have hcondval : (IScalar.ofIntCore
            ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
              (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val)
            (by
              show -2 ^ (IScalarTy.I64.numBits - 1) ≤ _ ∧ _ < 2 ^ (IScalarTy.I64.numBits - 1)
              rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl]
              have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
              have hlo := hlo_i; have hhi := hhi_i
              have hlo' := hlo_im1; have hhi' := hhi_im1
              rw [e2]; constructor <;> omega)).val = dv := by
          rw [IScalar.ofInt_val_eq, hdv_eq]
        -- bounds proof for `ofIntCore (get_i - get_{i-1})`
        have hboundA : -2 ^ (IScalarTy.I64.numBits - 1) ≤
            ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
              (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) ∧
            ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
              (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
          rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl]
          have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          have hlo := hlo_i; have hhi := hhi_i
          have hlo' := hlo_im1; have hhi' := hhi_im1
          rw [e2]; constructor <;> omega
        by_cases hc : dv > (0#i64)
        · -- dv > 0: the gain condition is true
          have hcond : (IScalar.ofIntCore
              ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val)
              hboundA) > (0#i64) := by
            rw [gt_iff_lt, IScalar.lt_equiv]
            have h0 : (0#i64 : Std.I64).val = 0 := rfl
            rw [h0, hcondval]; exact hc
          rw [if_pos hcond]
          -- `p + ofIntCore(...) = ok P`
          have hadd : p + IScalar.ofIntCore
              ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) hboundA = ok P := by
            have hbnd : -2 ^ (IScalarTy.I64.numBits - 1) ≤ p.val + (IScalar.ofIntCore
                ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                  (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) hboundA).val ∧
                p.val + (IScalar.ofIntCore
                ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                  (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) hboundA).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
              rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl, hcondval]
              have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
              have hpb' : p.val ≤ 10000 * i.val := hpb
              have hbnd30 : i.val ≤ 30000 := by omega
              constructor <;> omega
            have hres := iscalar_add_ok p _ hbnd
            rw [hres]
            congr 1
            apply IScalar.val_eq_imp
            have hlhs : (IScalar.ofIntCore
                ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                  (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val) hboundA).val = dv := hcondval
            have hrhs : P.val = p.val + dv := by
              rw [hPdef, IScalar.ofInt_val_eq, if_pos hc]
            rw [IScalar.ofInt_val_eq, hlhs, hrhs]
          rw [hadd]
          simp only [Std.pure_bind]
          rw [loop_unfold]
        · -- dv ≤ 0: the gain condition is false
          have hcond : ¬ (IScalar.ofIntCore
              ((prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
                (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val)
              hboundA) > (0#i64) := by
            intro hh
            rw [gt_iff_lt, IScalar.lt_equiv] at hh
            have h0 : (0#i64 : Std.I64).val = 0 := rfl
            rw [h0, hcondval] at hh
            have hc' : dv ≤ (0:ℤ) := not_lt.mp hc
            omega
          rw [if_neg hcond]
          simp only [Std.pure_bind]
          -- here the continuation profit is `p`, and `P = p` on values
          have hpP : p = P := by
            apply IScalar.val_eq_imp
            rw [hPdef, IScalar.ofInt_val_eq, if_neg hc]
            simp
          rw [hpP, loop_unfold]
      -- FG splits off the first term
      have hi_lt : i.val < n.val := (UScalar.lt_equiv i n).mp hcase
      have hFGsplit : FG prices i.val n.val =
          max (rawVal prices i.val - rawVal prices (i.val - 1)) 0 + FG prices (i.val + 1) n.val :=
        FG_cons prices i.val n.val hi_lt
      -- value of P
      have hPval2 : P.val = p.val + max dv 0 := by
        rw [hPdef, IScalar.ofInt_val_eq]
        have h0 : (0#i64 : Std.I64).val = 0 := rfl
        rw [h0]
        split_ifs with h <;> congr 1 <;> omega
      by_cases hjn : j < n
      · -- recurse
        have hm' : n.val - j.val < m := by
          rw [hjval]; omega
        have hPpb : P.val ≤ 10000 * j.val := by
          rw [hPval2, hjval]
          have hpb' : p.val ≤ 10000 * i.val := hpb
          have hbnd30 : i.val ≤ 30000 := by omega
          have hdvval : dv = (prices.val.get ⟨i.val, hi_len⟩ : Std.I64).val -
              (prices.val.get ⟨i.val - 1, hi1_len⟩ : Std.I64).val := by rw [hdv, hval_i, hval_im1]
          have e2 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
          rw [show (64 - 1 : ℕ) = 63 from rfl, e2] at haddp
          have := hlo_i; have := hhi_i; have := hlo_im1; have := hhi_im1
          have hdvbd' := hdvbd
          rw [show IScalarTy.I64.numBits = 64 from rfl, show (64 - 1 : ℕ) = 63 from rfl] at hdvbd'
          rw [hdvval] at haddp hdvbd' ⊢
          omega
        have hj1 : 1 ≤ j.val := by rw [hjval]; omega
        have hP0 : 0 ≤ P.val := by rw [hPval2]; positivity
        have hjb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have hnum := usize_numBits_ge
          have hjle : j.val < n.val := (UScalar.lt_equiv j n).mp hjn
          have hmono : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hnum
          have h32 : (30000:ℕ) < 2 ^ 32 := by norm_num
          omega
        obtain ⟨r, hr_lo, hr_val⟩ := ih (n.val - j.val) hm' j P rfl
          hj1 hjn hP0 hPpb hjb
        refine ⟨r, ?_, ?_⟩
        · rw [hbody]; exact hr_lo
        · rw [hr_val, hPval2, hFGsplit, hjval, ← hdv]; ring
      · -- base: j ≥ n, so i.val + 1 = n.val
        have hjeq : i.val + 1 = n.val := by
          have hjge : n.val ≤ j.val := not_lt.mp hjn
          rw [hjval] at hjge
          have hin' : i.val < n.val := hi_lt
          omega
        have hPdone : Aegis.MaxProfit.max_profit_loop prices P n j = ok P :=
          max_profit_loop_done prices P n j hjn
        refine ⟨P, ?_, ?_⟩
        · rw [hbody]; exact hPdone
        · rw [hPval2, hFGsplit, hjeq, FG_zero]; ring
    · exact absurd hin hcase

end Aegis.MaxProfit.Correctness

end -- Aegis.MaxProfit.Correctness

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

/-- `rawVal` is definitionally equal to `priceAt`. -/
theorem rawVal_eq_priceAt (prices : Slice Std.I64) (j : ℕ) :
    Aegis.MaxProfit.Correctness.rawVal prices j = priceAt prices j := rfl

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
  intro r hr
  -- length facts
  have hlen1 : (Slice.len prices).val = prices.val.length := rfl
  have hub : (Slice.len prices).val ≤ 30000 := by rw [hlen1]; exact hlen_hi
  -- rawVal bounds matching priceAt
  have hraw : ∀ j, j < prices.val.length →
      0 ≤ Aegis.MaxProfit.Correctness.rawVal prices j ∧
        Aegis.MaxProfit.Correctness.rawVal prices j ≤ 10000 := by
    intro j hj
    have := hbounds j hj
    simpa [Aegis.MaxProfit.Correctness.rawVal, priceAt] using this
  -- unfold max_profit to the loop
  have hloop : Aegis.MaxProfit.max_profit prices
      = Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize := by
    rw [Aegis.MaxProfit.max_profit]
  -- the key value computation: r.val = refProfit prices
  have hval : r.val = refProfit prices := by
    by_cases hcase : 1 < (Slice.len prices).val
    · -- length ≥ 2: run the main value lemma
      have hib : (1#usize : Std.Usize).val + 1 < 2 ^ System.Platform.numBits := by
        have hnum : 32 ≤ UScalarTy.Usize.numBits := Aegis.MaxProfit.Correctness.usize_numBits_ge
        have hmono : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hnum
        have h32 : (30000:ℕ) < 2 ^ 32 := by norm_num
        show (1#usize : Std.Usize).val + 1 < 2 ^ UScalarTy.Usize.numBits
        have h2 : ((1#usize : Std.Usize).val + 1 : ℕ) = 2 := by rfl
        rw [h2]
        calc (2:ℕ) < 30000 := by norm_num
          _ < 2 ^ 32 := h32
          _ ≤ 2 ^ UScalarTy.Usize.numBits := hmono
      obtain ⟨r', hr'_lo, hr'_val⟩ :=
        Aegis.MaxProfit.Correctness.max_profit_loop_val prices (Slice.len prices)
          hlen1 hub hraw ((Slice.len prices).val - 1)
          (1#usize) (0#i64) rfl (by rfl) hcase (by simp) (by simp) hib
      have hres : r = r' := by
        have hlo : Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize
            = ok r := by rw [← hloop]; exact hr
        rw [hr'_lo] at hlo
        exact (Aegis.MaxProfit.result_ok_injective _ _ hlo).symm
      subst hres
      have hFGval : r.val = Aegis.MaxProfit.Correctness.FG prices 1 (Slice.len prices).val := by
        rw [hr'_val]; simp
      have hFGref : Aegis.MaxProfit.Correctness.FG prices 1 (Slice.len prices).val
          = refProfit prices := by
        unfold Aegis.MaxProfit.Correctness.FG refProfit
        have hrng : (Slice.len prices).val - 1 = prices.val.length - 1 := by rw [hlen1]
        rw [hrng]
        apply List.foldl_ext
        intro acc k _
        have e1 : 1 + k = k + 1 := by ring
        have e2 : k + 1 - 1 = k := by omega
        rw [rawVal_eq_priceAt, rawVal_eq_priceAt, e1, e2]
      rw [hFGval, hFGref]
    · -- length = 1: loop returns 0 immediately, refProfit is empty sum
      have hlen_eq : (Slice.len prices).val = 1 := by omega
      have hdone : Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize
          = ok (0#i64) := by
        apply Aegis.MaxProfit.Correctness.max_profit_loop_done
        rw [UScalar.lt_equiv]
        intro hc
        have : (1#usize : Std.Usize).val < (Slice.len prices).val := hc
        rw [hlen_eq] at this
        simp at this
      have hr0 : r = (0#i64) := by
        have hlo : Aegis.MaxProfit.max_profit_loop prices 0#i64 (Slice.len prices) 1#usize
            = ok r := by rw [← hloop]; exact hr
        rw [hdone] at hlo
        exact (Aegis.MaxProfit.result_ok_injective _ _ hlo).symm
      subst hr0
      simp only [refProfit]
      have : prices.val.length - 1 = 0 := by omega
      rw [this]
      simp
  -- now use foldl_range_eq_zero_iff
  rw [hval]
  unfold refProfit
  rw [Aegis.MaxProfit.Correctness.foldl_range_eq_zero_iff
    (fun k => max (priceAt prices (k + 1) - priceAt prices k) 0)
    (prices.val.length - 1)
    (fun k => le_max_right _ _)]
  constructor
  · intro h i hi
    have hk : i < prices.val.length - 1 := by omega
    have hmax := h i hk
    -- max (...) 0 = 0 implies the argument ≤ 0
    have hle : priceAt prices (i + 1) - priceAt prices i ≤ 0 := by
      by_contra hc
      push_neg at hc
      have : 0 < max (priceAt prices (i + 1) - priceAt prices i) 0 :=
        lt_of_lt_of_le hc (le_max_left _ _)
      omega
    omega
  · intro h k hk
    have hle : priceAt prices (k + 1) ≤ priceAt prices k := h k (by omega)
    have : priceAt prices (k + 1) - priceAt prices k ≤ 0 := by omega
    simp [max_eq_right this]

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
