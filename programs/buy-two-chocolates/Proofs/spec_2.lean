import Aegis.BuyChoco.Code.Funs

/-
Proof of `spec_2` (buy-two-chocolates).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuyChoco.Code.BuyChocoLoop

/-!
Helper lemmas for reasoning about the loop generated for `Aegis.BuyChoco.buy_choco`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.BuyChoco

/-- Monotonicity of the step function defining the loop, with respect to the
pointwise order on functions into `Result`. -/
theorem loop_step_monotone {α : Type} {β : Type}
    (body : α → Result (ControlFlow α β)) :
    Lean.Order.monotone
      (fun (f : α → Result β) x =>
        (do let r ← body x
            match r with
              | ControlFlow.cont x => f x
              | ControlFlow.done x => ok x)) := by
  intro f g hfg
  intro x
  simp only
  apply Lean.Order.MonoBind.bind_mono_right
  intro v
  cases v with
  | cont x' => exact hfg x'
  | done x => exact Lean.Order.PartialOrder.rel_refl

/-- One-step unfolding equation for `Aeneas.Std.loop`. -/
theorem loop_step {α : Type} {β : Type}
    (body : α → Result (ControlFlow α β)) (s : α) :
    Aeneas.Std.loop body s =
      (do let r ← body s;
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done x => ok x) := by
  have key := Lean.Order.fix_eq
    (f := fun (f : α → Result β) x =>
      (do let r ← body x
          match r with
            | ControlFlow.cont x => f x
            | ControlFlow.done x => ok x))
    (loop_step_monotone body)
  conv_lhs => rw [Aeneas.Std.loop.eq_1]
  rfl

/-- When the index is within bounds, `Slice.index_usize` returns the element. -/
theorem index_usize_eq_ok {α : Type} (v : Slice α) (i : Std.Usize) (h : i < v.len) :
    Slice.index_usize v i = ok (v[i]) := by
  have hlen : UScalar.val i < v.val.length := h
  have hb : v[i]? = some v[i] := List.getElem?_eq_getElem hlen
  unfold Aeneas.Std.Slice.index_usize
  rw [hb]
  rfl

/-- Body reduction when the index is out of bounds: returns `done`. -/
theorem body_done {prices : Slice Std.I64} (n : Std.Usize) (min1 min2 : Std.I64)
    (i : Std.Usize) (hi : ¬ i < n) :
    buy_choco_loop.body prices n min1 min2 i = ok (ControlFlow.done (min1, min2)) := by
  unfold buy_choco_loop.body
  rw [if_neg hi]

/-- In-bounds characterization of the `+ 1` used in the loop body. -/
theorem uscalar_add_one_eq (i : Std.Usize)
    (hb : UScalar.val i + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ j : Std.Usize, UScalar.val j = UScalar.val i + 1 ∧
      i + 1#usize = ok j := by
  have hlt : UScalar.val i + 1 < 2 ^ UScalarTy.numBits UScalarTy.Usize :=
    UScalar.bound_suffices UScalarTy.Usize (UScalar.val i + 1) hb
  refine ⟨UScalar.ofNatCore (UScalar.val i + 1) hlt, ?_, ?_⟩
  · rfl
  · show UScalar.tryMk UScalarTy.Usize (UScalar.val i + 1) = _
    unfold UScalar.tryMk UScalar.tryMkOpt
    have hcb : UScalar.check_bounds UScalarTy.Usize (UScalar.val i + 1) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]
      exact hlt
    rw [dif_pos hcb]
    rfl

/-- Body reduction when the index is in bounds: returns `cont` with some updated
min values and the next index. -/
theorem body_cont {prices : Slice Std.I64} (n : Std.Usize) (min1 min2 : Std.I64)
    (i : Std.Usize) (hi : i < n) (hn : n = prices.len) (hi' : i < prices.len)
    (hb : UScalar.val i + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hmin : 1 ≤ min1.val ∧ min1.val ≤ 101 ∧ 1 ≤ min2.val ∧ min2.val ≤ 101)
    (hp : 1 ≤ (prices[i]'hi').val ∧ (prices[i]'hi').val ≤ 100) :
    ∃ a b : Std.I64, ∃ j : Std.Usize, UScalar.val j = UScalar.val i + 1 ∧
      buy_choco_loop.body prices n min1 min2 i =
        ok (ControlFlow.cont (a, b, j)) ∧
      (1 ≤ a.val ∧ a.val ≤ 101 ∧ 1 ≤ b.val ∧ b.val ≤ 101) := by
  obtain ⟨j, hj, hadd⟩ := uscalar_add_one_eq i hb
  have hib : UScalar.val i < prices.val.length := hi'
  unfold buy_choco_loop.body
  rw [if_pos hi]
  have hidx : Slice.index_usize prices i = ok (prices[i]) :=
    index_usize_eq_ok prices i hi'
  rw [hidx]
  rw [show (i + 1#usize : Result (Std.Usize)) = ok j from hadd]
  obtain ⟨hm1a, hm1b, hm2a, hm2b⟩ := hmin
  obtain ⟨hpa, hpb⟩ := hp
  simp only [bind_ok]
  split
  · simp only [bind_ok]; exact ⟨prices[i], min1, j, hj, rfl,
      ⟨hpa, hpb.trans (by norm_num), hm1a, hm1b⟩⟩
  · split
    · simp only [bind_ok]; exact ⟨min1, prices[i], j, hj, rfl,
        ⟨hm1a, hm1b, hpa, hpb.trans (by norm_num)⟩⟩
    · simp only [bind_ok]; exact ⟨min1, min2, j, hj, rfl,
        ⟨hm1a, hm1b, hm2a, hm2b⟩⟩

theorem one_le_cMax_usize : 1 ≤ UScalar.cMax UScalarTy.Usize := by
  unfold UScalar.cMax UScalar.rMax
  decide

/-- The loop terminates and returns `ok`, with the resulting pair of mins staying
in `[1, 101]` provided the initial pair does. -/
theorem buy_choco_loop_ok_bounds (prices : Slice Std.I64) (n : Std.Usize) (hn : n = prices.len)
    (hnc : UScalar.val n ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (min1 min2 : Std.I64) (i : Std.Usize),
      UScalar.val i ≤ UScalar.val n →
      (1 ≤ min1.val ∧ min1.val ≤ 101 ∧ 1 ≤ min2.val ∧ min2.val ≤ 101) →
      (∀ j, j < n → ∀ hj : j < prices.len,
        1 ≤ (prices[j]'hj).val ∧ (prices[j]'hj).val ≤ 100) →
      ∃ r : Std.I64 × Std.I64,
        buy_choco_loop prices min1 min2 n i = ok r ∧
        (1 ≤ r.1.val ∧ r.1.val ≤ 101 ∧ 1 ≤ r.2.val ∧ r.2.val ≤ 101) := by
  intro min1 min2 i
  induction hi : (UScalar.val n - UScalar.val i) using Nat.strong_induction_on
    generalizing min1 min2 i with
  | _ k IH =>
    intro hle hbound hprice
    by_cases hi : i < n
    · have hb : UScalar.val i + 1 ≤ UScalar.cMax UScalarTy.Usize := by
        have hin : UScalar.val i < UScalar.val n := hi
        omega
      have hin' : i < prices.len := hn ▸ hi
      have hp : 1 ≤ (prices[i]'hin').val ∧ (prices[i]'hin').val ≤ 100 :=
        hprice i hi hin'
      obtain ⟨a, b, j, hj, hbody, hab⟩ :=
        body_cont n min1 min2 i hi hn hin' hb hbound hp
      have hjle : UScalar.val j ≤ UScalar.val n := by
        have hin : UScalar.val i < UScalar.val n := hi
        omega
      have hmeasure : UScalar.val n - UScalar.val j < k := by
        have hin : UScalar.val i < UScalar.val n := hi
        omega
      obtain ⟨r, hr, hrbound⟩ :=
        IH (UScalar.val n - UScalar.val j) hmeasure a b j rfl hjle hab hprice
      refine ⟨r, ?_, hrbound⟩
      have hstep := loop_step
        (fun (x : Std.I64 × Std.I64 × Std.Usize) =>
          buy_choco_loop.body prices n x.1 x.2.1 x.2.2) (min1, min2, i)
      show Aeneas.Std.loop _ (min1, min2, i) = _
      rw [hstep, hbody]
      simp only [bind_ok]
      exact hr
    · refine ⟨(min1, min2), ?_, hbound⟩
      have hstep := loop_step
        (fun (x : Std.I64 × Std.I64 × Std.Usize) =>
          buy_choco_loop.body prices n x.1 x.2.1 x.2.2) (min1, min2, i)
      show Aeneas.Std.loop _ (min1, min2, i) = _
      rw [hstep, body_done n min1 min2 i hi]
      simp only [bind_ok]

/-- Round-trip: the integer value of `ofIntCore v h` is `v`, for `v` in range. -/
theorem ofIntCore_val_aux (v : ℤ) (h : -2 ^ (IScalarTy.numBits IScalarTy.I64 - 1) ≤ v ∧ v < 2 ^ (IScalarTy.numBits IScalarTy.I64 - 1)) :
    (IScalar.ofIntCore v h).val = v := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  rw [BitVec.toInt_ofFin]
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  simp only [Fin.val_mk, hnb]
  norm_num only
  -- goal: (↑(v % 18446744073709551616).toNat).bmod 18446744073709551616 = v
  have hnn : (0 : ℤ) ≤ v % 18446744073709551616 := Int.emod_nonneg v (by norm_num)
  rw [Int.toNat_of_nonneg hnn]
  rw [Int.bmod_def]
  norm_num only
  have hmod : (v % 18446744073709551616) % 18446744073709551616 = v % 18446744073709551616 :=
    Int.emod_emod_of_dvd v dvd_rfl
  rw [hmod]
  have hpow : (2 : ℤ) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    rw [hnb]; norm_num
  have hvlt : v < 18446744073709551616 := by
    have hh : v < 2 ^ (IScalarTy.I64.numBits - 1) := h.2
    rw [hpow] at hh; omega
  have hvlt2 : v < 9223372036854775808 := by
    have hh : v < 2 ^ (IScalarTy.I64.numBits - 1) := h.2
    rw [hpow] at hh; omega
  have hvge : -9223372036854775808 ≤ v := by
    have : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v := h.1
    rw [hnb] at this; norm_num at this ⊢; omega
  by_cases hc : (v % 18446744073709551616) < 9223372036854775808
  · rw [if_pos hc]
    have hge0 : (0 : ℤ) ≤ v := by
      by_contra hneg
      push_neg at hneg
      have hid := Int.emod_add_ediv_mul v 18446744073709551616
      have hdiv : v / 18446744073709551616 = -1 := by
        rw [Int.ediv_eq_iff_of_pos (by norm_num)]; norm_num; omega
      rw [hdiv] at hid
      -- hid : v % C + (-1) * C = v, so v % C = v + C ≥ C - 2^63 = threshold
      omega
    have hv : v % 18446744073709551616 = v := Int.emod_eq_of_lt hge0 hvlt
    omega
  · rw [if_neg hc]
    have hneg : v < 0 := by
      by_contra hge
      push_neg at hge
      have hv0 : v % 18446744073709551616 = v := Int.emod_eq_of_lt hge hvlt
      rw [hv0] at hc
      exact absurd hvlt2 (by omega)
    have hid := Int.emod_add_ediv_mul v 18446744073709551616
    have h2 : v / 18446744073709551616 = -1 := by
      rw [Int.ediv_eq_iff_of_pos (by norm_num)]; norm_num; omega
    rw [h2] at hid
    omega

/-- Adding two `I64` scalars whose nonnegative integer sum fits in `[0, 2^63)`
returns `ok` with the obvious value. -/
theorem scalar_add_ok (x y : Std.I64)
    (hxn : (0 : ℤ) ≤ x.val) (hyn : (0 : ℤ) ≤ y.val)
    (hhi : (x.val : ℤ) + (y.val : ℤ) < 2 ^ 63) :
    ∃ z : Std.I64, x + y = ok z ∧ z.val = (x.val + y.val) := by
  have hlo : (0 : ℤ) ≤ x.val + y.val := by linarith
  have hbnd : IScalar.check_bounds IScalarTy.I64 ((x.val : ℤ) + (y.val : ℤ)) = true := by
    show decide (-2 ^ (64 - 1) ≤ (x.val : ℤ) + (y.val : ℤ) ∧
      (x.val : ℤ) + (y.val : ℤ) < 2 ^ (64 - 1)) = true
    rw [decide_eq_true_eq]
    refine ⟨by
      have : (-2 : ℤ) ^ (64 - 1) ≤ 0 := by norm_num
      exact le_trans this hlo, ?_⟩
    simpa using hhi
  refine ⟨IScalar.ofIntCore ((x.val : ℤ) + (y.val : ℤ))
    ⟨by
      have : (-2 : ℤ) ^ (64 - 1) ≤ 0 := by norm_num
      exact le_trans this hlo, by simpa using hhi⟩, ?_, ?_⟩
  · show IScalar.add x y = _
    show IScalar.tryMk IScalarTy.I64 ((x.val : ℤ) + (y.val : ℤ)) = _
    unfold IScalar.tryMk IScalar.tryMkOpt
    rw [dif_pos hbnd]
    rfl
  · exact ofIntCore_val_aux _ _

/-- Subtracting two `I64` scalars whose difference fits in `[-2^63, 2^63)`
returns `ok` with the obvious value. -/
theorem scalar_sub_ok (x y : Std.I64)
    (hlo : -2 ^ 63 ≤ (x.val : ℤ) - (y.val : ℤ))
    (hhi : (x.val : ℤ) - (y.val : ℤ) < 2 ^ 63) :
    ∃ z : Std.I64, x - y = ok z ∧ z.val = (x.val : ℤ) - (y.val : ℤ) := by
  have hbnd : IScalar.check_bounds IScalarTy.I64 ((x.val : ℤ) - (y.val : ℤ)) = true := by
    show decide (-2 ^ (64 - 1) ≤ (x.val : ℤ) - (y.val : ℤ) ∧
      (x.val : ℤ) - (y.val : ℤ) < 2 ^ (64 - 1)) = true
    rw [decide_eq_true_eq]
    constructor
    · simpa using hlo
    · simpa using hhi
  refine ⟨IScalar.ofIntCore ((x.val : ℤ) - (y.val : ℤ))
    ⟨by simpa using hlo, by simpa using hhi⟩, ?_, ?_⟩
  · show IScalar.sub x y = _
    show IScalar.tryMk IScalarTy.I64 ((x.val : ℤ) - (y.val : ℤ)) = _
    unfold IScalar.tryMk IScalar.tryMkOpt
    rw [dif_pos hbnd]
    rfl
  · exact ofIntCore_val_aux _ _

/-- The loop, started at index `0` with minimum seed `101`, returns `ok` with both
components in `[1, 101]`, provided the price bounds hold. -/
theorem buy_choco_loop_returns (prices : Slice Std.I64) (n : Std.Usize) (hn : n = prices.len)
    (hnc : UScalar.val n ≤ UScalar.cMax UScalarTy.Usize)
    (hprice : ∀ j, j < n → ∀ hj : j < prices.len,
      1 ≤ (prices[j]'hj).val ∧ (prices[j]'hj).val ≤ 100) :
    ∃ r : Std.I64 × Std.I64,
      buy_choco_loop prices 101#i64 101#i64 n 0#usize = ok r ∧
      (1 ≤ r.1.val ∧ r.1.val ≤ 101 ∧ 1 ≤ r.2.val ∧ r.2.val ≤ 101) := by
  have h0le : UScalar.val (0#usize) ≤ UScalar.val n := by
    have h0 : UScalar.val (0#usize) = 0 := by decide
    rw [h0]; exact Nat.zero_le _
  have hv101 : (101#i64).val = 101 := by decide
  have hbound : (1 ≤ (101#i64).val ∧ (101#i64).val ≤ 101 ∧
      1 ≤ (101#i64).val ∧ (101#i64).val ≤ 101) := by
    rw [hv101]; norm_num
  exact buy_choco_loop_ok_bounds prices n hn hnc 101#i64 101#i64 0#usize h0le hbound hprice

/-- `buy_choco` always returns a result. -/
theorem buy_choco_ok (prices : Slice Std.I64) (money : Std.I64)
    (hnc : UScalar.val (Slice.len prices) ≤ UScalar.cMax UScalarTy.Usize)
    (hmoney1 : (0 : ℤ) ≤ money.val) (hmoney100 : money.val ≤ 100)
    (hprice : ∀ j, j < Slice.len prices → ∀ hj : j < prices.len,
      1 ≤ (prices[j]'hj).val ∧ (prices[j]'hj).val ≤ 100) :
    ∃ r : Std.I64, buy_choco prices money = ok r := by
  obtain ⟨r, hloop, hr⟩ := buy_choco_loop_returns prices (Slice.len prices) rfl hnc hprice
  obtain ⟨m1v, m1v2, m2v, m2v2⟩ := hr
  have h1 : (0 : ℤ) ≤ r.1.val := by omega
  have h2 : (0 : ℤ) ≤ r.2.val := by omega
  -- total = r.1 + r.2, in [2, 202]
  obtain ⟨a, ha_eq, ha_val⟩ := scalar_add_ok r.1 r.2 h1 h2
    (by have : r.1.val ≤ 101 := m1v2; have : r.2.val ≤ 101 := m2v2; norm_num; omega)
  -- unfold buy_choco
  have hval_a_lo : (2 : ℤ) ≤ a.val := by rw [ha_val]; omega
  have hval_a_hi : a.val ≤ 202 := by rw [ha_val]; omega
  have hsum : r.1 + r.2 = ok a := ha_eq
  unfold Aegis.BuyChoco.buy_choco
  dsimp only
  rw [hloop]
  obtain ⟨x, y⟩ := r
  simp only at hsum ⊢
  rw [bind_ok]
  by_cases hcm : a ≤ money
  · -- money - total, scalar sub, in [-98, 98]
    have hcmval : a.val ≤ money.val := (IScalar.le_equiv a money).1 hcm
    obtain ⟨z, hz_eq, hz_val⟩ := scalar_sub_ok money a
      (by norm_num; omega) (by norm_num; omega)
    refine ⟨z, ?_⟩
    show (do let total ← x + y;
              if total ≤ money then money - total else ok money) = ok z
    rw [hsum]
    simp only [bind_ok]
    rw [if_pos hcm, hz_eq]
  · refine ⟨money, ?_⟩
    show (do let total ← x + y;
              if total ≤ money then money - total else ok money) = ok money
    rw [hsum]
    simp only [bind_ok]
    rw [if_neg hcm]

end Aegis.BuyChoco

end -- Aegis.BuyChoco.Code.BuyChocoLoop

/-!
# Specifications of `Aegis.BuyChoco.buy_choco`

LeetCode problem `buy-two-chocolates`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.BuyChoco

  def vals (prices : Slice Std.I64) : List ℤ := prices.val.map (fun p => p.val)

  def getVal (prices : Slice Std.I64) (i : ℕ) : ℤ := (vals prices)[i]!

  def pairSums : List ℤ → List ℤ
    | [] => []
    | x :: xs => xs.map (fun y => x + y) ++ pairSums xs

  def pairSumMin (l : List ℤ) : ℤ :=
    match pairSums l with
    | [] => 0
    | x :: xs => xs.foldr min x

  def IsReordering (l l' : List ℤ) : Prop := l.Perm l'

  /-- Let n = len(prices), and let s be the minimum of prices[i] + prices[j] over all integer pairs (i, j) with 0 <= i < j < n. The function returns a result r and r = (if s <= money then money - s else money).
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_1 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ) (s : ℤ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (hs : s = pairSumMin (vals prices)) :
      ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r ∧
        r.val = if s ≤ money.val then money.val - s else money.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ) (s : ℤ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (hs : s = pairSumMin (vals prices)), ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r ∧
          r.val = if s ≤ money.val then money.val - s else money.val) := by
    sorry

  /-- For every input satisfying the preconditions, the function returns a result r; it does not fail due to overflow, out-of-bounds access, panic, or any other reason.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_2 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100) :
      ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r := by
    have hnc : UScalar.val (Slice.len prices) ≤ UScalar.cMax UScalarTy.Usize := by
      have hv : UScalar.val (Slice.len prices) = prices.val.length := rfl
      have hlen50 : prices.val.length ≤ 50 := by omega
      have hcmax : (4294967295 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
      rw [hv]
      omega
    have hmoney1' : (0 : ℤ) ≤ money.val := by omega
    have hprice : ∀ j, j < Slice.len prices → ∀ hj : j < prices.len,
        1 ≤ (prices[j]'hj).val ∧ (prices[j]'hj).val ≤ 100 := by
      intro j hj hjl
      have hjn : (UScalar.val j) < n := by
        have : UScalar.val j < prices.val.length := hjl
        omega
      have hjlen : (UScalar.val j) < prices.val.length := hjn.trans_eq hlen
      have hb := hbound (UScalar.val j) hjn
      have hgval : getVal prices (UScalar.val j) = (prices[j]'hj).val := by
        unfold getVal vals
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hjlen, Option.map_some, Option.getD_some]
        rfl
      rw [hgval] at hb
      exact hb
    exact Aegis.BuyChoco.buy_choco_ok prices money hnc hmoney1' hmoney100 hprice

  theorem spec_2_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100), ∃ r : Std.I64, Aegis.BuyChoco.buy_choco prices money = ok r) := by
    sorry

  /-- Whenever the function returns a result r, 0 <= r <= money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_3 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      0 ≤ r.val ∧ r.val ≤ money.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), 0 ≤ r.val ∧ r.val ≤ money.val) := by
    sorry

  /-- Whenever the function returns a result r and there exist indices i, j with 0 <= i < j < n and prices[i] + prices[j] <= money, then 0 <= r <= money - 2, and in particular r < money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_4 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val) :
      0 ≤ r.val ∧ r.val ≤ money.val - 2 ∧ r.val < money.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val), 0 ≤ r.val ∧ r.val ≤ money.val - 2 ∧ r.val < money.val) := by
    sorry

  /-- Whenever the function returns a result r, the equality r = money holds if and only if for every pair of indices i, j with 0 <= i < j < n, prices[i] + prices[j] > money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_5 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      (r.val = money.val ↔
        ∀ i j, i < j → j < n → money.val < getVal prices i + getVal prices j) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), (r.val = money.val ↔
          ∀ i j, i < j → j < n → money.val < getVal prices i + getVal prices j)) := by
    sorry

  /-- Whenever the function returns a result r with r < money, there exist indices i, j with 0 <= i < j < n such that prices[i] + prices[j] = money - r.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_6 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hlt : r.val < money.val) :
      ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val - r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hlt : r.val < money.val), ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val - r.val) := by
    sorry

  /-- Whenever the function returns a result r, every pair of indices i, j with 0 <= i < j < n satisfies prices[i] + prices[j] >= money - r.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_7 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      ∀ i j, i < j → j < n → money.val - r.val ≤ getVal prices i + getVal prices j := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), ∀ i j, i < j → j < n → money.val - r.val ≤ getVal prices i + getVal prices j) := by
    sorry

  /-- Whenever the function returns a result r, r = 0 if and only if there exist indices i, j with 0 <= i < j < n such that prices[i] + prices[j] = money, and for every pair of indices a, b with 0 <= a < b < n, prices[a] + prices[b] >= money.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_8 (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r) :
      (r.val = 0 ↔
        (∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val) ∧
          (∀ a b, a < b → b < n → money.val ≤ getVal prices a + getVal prices b)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (prices : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r), (r.val = 0 ↔
          (∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j = money.val) ∧
            (∀ a b, a < b → b < n → money.val ≤ getVal prices a + getVal prices b))) := by
    sorry

  /-- Whenever the function returns r on (prices, money) and returns r' on (prices', money), r = r'.
    Preconditions: prices and prices' are slices of 64-bit integers of the same length n with 2 <= n <= 50; every entry of prices and of prices' is between 1 and 100; prices' is a reordering (permutation) of the entries of prices; money is a 64-bit integer with 1 <= money <= 100. -/
  theorem spec_9 (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
      (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
      (hperm : IsReordering (vals prices) (vals prices'))
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r') :
      r.val = r'.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
        (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
        (hperm : IsReordering (vals prices) (vals prices'))
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r'), r.val = r'.val) := by
    sorry

  /-- Whenever the function returns r on (prices, money) and returns r' on (prices', money), r' <= r.
    Preconditions: prices and prices' are slices of 64-bit integers of the same length n with 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100 and 1 <= prices'[i] <= 100; for every i with 0 <= i < n, prices'[i] >= prices[i]; money is a 64-bit integer with 1 <= money <= 100; each of prices and prices' has at least one pair of distinct indices whose sum is at most money. -/
  theorem spec_10 (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
      (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
      (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
      (hmono : ∀ i, i < n → getVal prices i ≤ getVal prices' i)
      (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
      (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val)
      (hpair' : ∃ i j, i < j ∧ j < n ∧ getVal prices' i + getVal prices' j ≤ money.val)
      (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
      (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r') :
      r'.val ≤ r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (prices prices' : Slice Std.I64) (money : Std.I64) (n : ℕ)
        (hlen : n = prices.val.length) (hlen' : n = prices'.val.length)
        (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hbound' : ∀ i, i < n → 1 ≤ getVal prices' i ∧ getVal prices' i ≤ 100)
        (hmono : ∀ i, i < n → getVal prices i ≤ getVal prices' i)
        (hmoney1 : 1 ≤ money.val) (hmoney100 : money.val ≤ 100)
        (hpair : ∃ i j, i < j ∧ j < n ∧ getVal prices i + getVal prices j ≤ money.val)
        (hpair' : ∃ i j, i < j ∧ j < n ∧ getVal prices' i + getVal prices' j ≤ money.val)
        (r r' : Std.I64) (hr : Aegis.BuyChoco.buy_choco prices money = ok r)
        (hr' : Aegis.BuyChoco.buy_choco prices' money = ok r'), r'.val ≤ r.val) := by
    sorry

  /-- Let s be the minimum of prices[i] + prices[j] over all 0 <= i < j < n. If s <= money1, and the function returns r1 on (prices, money1) and r2 on (prices, money2), then r2 = r1 + d.
    Preconditions: prices is a slice of 64-bit integers with n = len(prices) satisfying 2 <= n <= 50; for every i with 0 <= i < n, 1 <= prices[i] <= 100; money1 and money2 are 64-bit integers with 1 <= money1 <= money2 <= 100, and d = money2 - money1. -/
  theorem spec_11 (prices : Slice Std.I64) (money1 money2 : Std.I64) (n : ℕ) (d : ℤ)
      (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
      (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
      (hmoney1 : 1 ≤ money1.val) (hmoney12 : money1.val ≤ money2.val)
      (hmoney2 : money2.val ≤ 100)
      (hd : d = money2.val - money1.val)
      (s : ℤ) (hs : s = pairSumMin (vals prices)) (hsm : s ≤ money1.val)
      (r1 r2 : Std.I64) (hr1 : Aegis.BuyChoco.buy_choco prices money1 = ok r1)
      (hr2 : Aegis.BuyChoco.buy_choco prices money2 = ok r2) :
      r2.val = r1.val + d := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (prices : Slice Std.I64) (money1 money2 : Std.I64) (n : ℕ) (d : ℤ)
        (hlen : n = prices.val.length) (hn2 : 2 ≤ n) (hn50 : n ≤ 50)
        (hbound : ∀ i, i < n → 1 ≤ getVal prices i ∧ getVal prices i ≤ 100)
        (hmoney1 : 1 ≤ money1.val) (hmoney12 : money1.val ≤ money2.val)
        (hmoney2 : money2.val ≤ 100)
        (hd : d = money2.val - money1.val)
        (s : ℤ) (hs : s = pairSumMin (vals prices)) (hsm : s ≤ money1.val)
        (r1 r2 : Std.I64) (hr1 : Aegis.BuyChoco.buy_choco prices money1 = ok r1)
        (hr2 : Aegis.BuyChoco.buy_choco prices money2 = ok r2), r2.val = r1.val + d) := by
    sorry

  end AegisSpec.BuyChoco
