import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_9` (bitwise-or-of-all-subsequence-sums).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.SubsequenceSumOr.Dev.SubseqSumOr

/-!
Helper lemmas for the correctness of `subsequence_sum_or`.
-/

open Aeneas Aeneas.Std
open Aegis.SubsequenceSumOr

namespace Aegis.SpecHelpers.SubsequenceSumOr

/-- The underlying integer value of an `Std.I64`. -/
def val64 (a : Std.I64) : Int := (a : Int)

/-- `tryMk` of an in-range value is `ok`. -/
theorem tryMk_eq_ok (z : Int) (h : Aeneas.Std.IScalar.inBounds Aeneas.Std.IScalarTy.I64 z) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 z =
      Result.ok (Aeneas.Std.IScalar.ofIntCore z ⟨h.1, h.2⟩) := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  simp only [Result.ofOption]
  rw [dif_pos]
  have h2 : (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧ z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) := h
  norm_num at h2 ⊢
  exact h2

/-- The addition of two `I64` values, when in range, is `ok` of the sum. -/
theorem add_eq_of_inBounds (a b : Std.I64)
    (h : Aeneas.Std.IScalar.inBounds Aeneas.Std.IScalarTy.I64 ((a : Int) + (b : Int))) :
    ∃ w : Std.I64, a + b = Result.ok w ∧ (w : Int) = (a : Int) + (b : Int) := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore ((a : Int) + (b : Int)) ⟨h.1, h.2⟩, ?_, ?_⟩
  · have hab : a + b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 ((a : Int) + (b : Int)) := by
      unfold Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
      rfl
    rw [hab, tryMk_eq_ok _ ⟨h.1, h.2⟩]
  · exact Aeneas.Std.IScalar.ofInt_val_eq ⟨h.1, h.2⟩

/-- Bit 0 (parity) of a bitwise OR. -/
theorem nat_bit0_or (m n : ℕ) :
    (m ||| n) % 2 = max (m % 2) (n % 2) := by
  have hm : m.testBit 0 = decide (m % 2 = 1) := Nat.testBit_zero m
  have hn : n.testBit 0 = decide (n % 2 = 1) := Nat.testBit_zero n
  have hmn : (m ||| n).testBit 0 = (m.testBit 0 || n.testBit 0) := Nat.testBit_or m n 0
  have hmn3 : (m ||| n).testBit 0 = decide ((m ||| n) % 2 = 1) := Nat.testBit_zero _
  rw [hm, hn] at hmn
  have key : decide ((m ||| n) % 2 = 1) = (decide (m % 2 = 1) || decide (n % 2 = 1)) := by
    rw [← hmn3, hmn]
  have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hmn2 : (m ||| n) % 2 = 0 ∨ (m ||| n) % 2 = 1 := by omega
  rcases hm2 with h1 | h1 <;> rcases hn2 with h2 | h2 <;>
    rw [h1, h2] at key <;> rcases hmn2 with h3 | h3 <;> rw [h3] at key <;>
    rw [h1, h2, h3] <;> simp_all

/-- Bit 0 (parity) of a bitwise OR on `I64`. -/
theorem bit0_or (a b : Std.I64) :
    ((a ||| b).val) % 2 = max (a.val % 2) (b.val % 2) := by
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := Aeneas.Std.IScalarTy.I64_numBits_eq
  have hval : ∀ x : Std.I64, x.val % 2 = (x.bv.toNat : Int) % 2 := by
    intro x
    show x.bv.toInt % 2 = (x.bv.toNat : Int) % 2
    rw [BitVec.toInt_eq_toNat_cond]; split <;> push_cast <;> ring_nf <;> omega
  have hab : (a ||| b).bv = a.bv ||| b.bv := rfl
  have bit64 : ∀ c : BitVec 64, c.toInt % 2 = (c.toNat : Int) % 2 := by
    intro c
    rw [BitVec.toInt_eq_toNat_cond]; split <;> push_cast <;> ring_nf <;> omega
  have hcomb : ((a ||| b).val) % 2 = ((a.bv ||| b.bv).toNat : Int) % 2 := by
    rw [show (a ||| b).val = ((a ||| b).bv).toInt from rfl, hab]
    exact bit64 _
  rw [hcomb, BitVec.toNat_or]
  have hnat := nat_bit0_or (a.bv.toNat) (b.bv.toNat)
  have e1 : a.val % 2 = ((a.bv.toNat % 2 : ℕ) : Int) := by
    rw [hval a]; push_cast; ring_nf
  have e2 : b.val % 2 = ((b.bv.toNat % 2 : ℕ) : Int) := by
    rw [hval b]; push_cast; ring_nf
  rw [e1, e2]
  set m := a.bv.toNat with hm_def
  set n := b.bv.toNat with hn_def
  have hnat' : (m ||| n) % 2 = max (m % 2) (n % 2) := hnat
  have hb1 : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hb2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
    rw [h1, h2] at hnat' <;> omega

/-- The value at index `k` of `nums` as an integer. -/
def xval (nums : Slice Std.I64) (k : ℕ) : Int := (nums.val.getD k 0#i64).val

/-- Prefix sum of the first `k` values. -/
def prefixSum (nums : Slice Std.I64) (k : ℕ) : Int :=
  ∑ j ∈ Finset.range k, xval nums j

theorem prefixSum_succ (nums : Slice Std.I64) (k : ℕ) :
    prefixSum nums (k + 1) = prefixSum nums k + xval nums k := by
  simp [prefixSum, Finset.sum_range_succ]

theorem prefixSum_zero (nums : Slice Std.I64) : prefixSum nums 0 = 0 := by
  simp [prefixSum]

/-- If all values up to `k` are nonnegative, the prefix sum is nonnegative. -/
theorem prefixSum_nonneg (nums : Slice Std.I64) (k : ℕ)
    (hnn : ∀ j, j < k → 0 ≤ xval nums j) : 0 ≤ prefixSum nums k := by
  apply Finset.sum_nonneg
  intro j hj
  exact hnn j (Finset.mem_range.mp hj)

/-- Each value bounded, so the prefix sum is bounded by `k * B`. -/
theorem prefixSum_le (nums : Slice Std.I64) (k : ℕ) (B : Int)
    (hnn : ∀ j, j < k → 0 ≤ xval nums j)
    (hub : ∀ j, j < k → xval nums j ≤ B) :
    prefixSum nums k ≤ k * B := by
  calc prefixSum nums k ≤ ∑ _j ∈ Finset.range k, B := by
        apply Finset.sum_le_sum
        intro j hj
        exact hub j (Finset.mem_range.mp hj)
    _ = k * B := by simp [mul_comm]

/-- If every value up to `k` is even, the prefix sum is even. -/
theorem prefixSum_even_of_even (nums : Slice Std.I64) (k : ℕ)
    (hev : ∀ j, j ≤ k → xval nums j % 2 = 0) :
    prefixSum nums (k + 1) % 2 = 0 := by
  induction k with
  | zero =>
    rw [prefixSum_succ, prefixSum_zero]
    simp [hev 0 (le_refl 0)]
  | succ m ih =>
    rw [prefixSum_succ]
    have h1 : prefixSum nums (m + 1) % 2 = 0 := ih (fun j hj => hev j (Nat.le_succ_of_le hj))
    have h2 : xval nums (m + 1) % 2 = 0 := hev (m + 1) (le_refl _)
    omega

/-- The parity equivalence at index `m` (assuming values are bounded for the range). -/
theorem exists_parity_equiv (nums : Slice Std.I64) (m : ℕ) (hm : m ≤ nums.val.length) :
    (∃ k, k < m ∧ (xval nums k % 2 = 1 ∨ prefixSum nums (k + 1) % 2 = 1)) ↔
      (∃ k, k < m ∧ xval nums k % 2 = 1) := by
  constructor
  · rintro ⟨k, hk, hor⟩
    rcases hor with h | h
    · exact ⟨k, hk, h⟩
    · -- prefixSum (k+1) odd ⟹ some xval odd among j ≤ k
      by_contra hcon
      push_neg at hcon
      have hev : ∀ j, j ≤ k → xval nums j % 2 = 0 := by
        intro j hj
        have hjm : j < m := lt_of_le_of_lt hj hk
        rcases Int.even_or_odd (xval nums j) with he | ho
        · exact Int.even_iff.mp he
        · exfalso; exact hcon j hjm (Int.odd_iff.mp ho)
      have := prefixSum_even_of_even nums k hev
      omega
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, Or.inl h⟩

/-- Base case: when the index is out of bounds, the loop terminates. -/
theorem loop_base (nums : Slice Std.I64) (ans sum : Std.I64) (n i : Std.Usize)
    (hi : ¬ (i < n)) :
    subsequence_sum_or_loop nums ans sum n i = Result.ok ans := by
  rw [subsequence_sum_or_loop, Aeneas.Std.loop.eq_1]
  simp only []
  rw [subsequence_sum_or_loop.body.eq_1, if_neg hi, bind_ok]

theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize)
    (hi : i.val < nums.val.length) :
    Slice.index_usize nums i = Result.ok (nums.val.getD i.val 0#i64) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  show Result.ok ((nums.val)[i.val]) = _
  congr 1
  exact (List.getD_eq_getElem _ _ hi).symm

/-- Step case: one iteration of the loop. Here `xw`, `w`, `v` are the concrete
values of the index entry, the sum, and the index increment, assuming the
corresponding additions stay in bounds. -/
theorem loop_step_body (nums : Slice Std.I64) (ans sm : Std.I64) (n i : Std.Usize)
    (hi : i < n)
    (xw : Std.I64) (hxw : Slice.index_usize nums i = Result.ok xw)
    (w : Std.I64) (hw : sm + xw = Result.ok w)
    (v : Std.Usize) (hv : i + 1#usize = Result.ok v) :
    subsequence_sum_or_loop nums ans sm n i =
      subsequence_sum_or_loop nums ((ans ||| xw) ||| w) w n v := by
  rw [subsequence_sum_or_loop, Aeneas.Std.loop.eq_1]
  simp only [subsequence_sum_or_loop.body.eq_1, if_pos hi, hxw, hw, hv,
    bind_ok, lift]
  conv_rhs => rw [subsequence_sum_or_loop]
  conv_rhs => dsimp only [subsequence_sum_or_loop.body, lift]
  conv_rhs => simp only [bind_ok]

-- PROBE: Usize increment in bounds
set_option maxRecDepth 4000 in
theorem usize_succ_ok (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = Result.ok (⟨i.val + 1, h⟩ : UScalar UScalarTy.Usize) := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add
    Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.UScalar.check_bounds
  simp only [Result.ofOption]
  rw [dif_pos (show decide (↑i + ↑(1#usize) < 2 ^ UScalarTy.Usize.numBits) = true by
    rw [decide_eq_true_eq]; exact h)]
  rfl

/-- If `i.val + 1 < 2 ^ numBits` we have the in-bounds increment. -/
theorem usize_succ_ok' (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize) = Result.ok (⟨i.val + 1, h⟩ : UScalar UScalarTy.Usize) :=
  usize_succ_ok i h

/-- A bound: any Usize value is less than `2 ^ numBits`. -/
theorem usize_lt_pow (i : Std.Usize) : i.val < 2 ^ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  show i.val < 2 ^ System.Platform.numBits
  match i with
  | ⟨v, hv⟩ => exact hv

/-- The parity contribution of indices `[lo, hi)`: whether some index `k` in range
has an odd value or an odd prefix sum. -/
def contrib (nums : Slice Std.I64) (lo hi : ℕ) : Prop :=
  ∃ k, lo ≤ k ∧ k < hi ∧ (xval nums k % 2 = 1 ∨ prefixSum nums (k + 1) % 2 = 1)

theorem contrib_false_of_ge (nums : Slice Std.I64) (lo hi : ℕ) (h : hi ≤ lo) :
    ¬ contrib nums lo hi := by
  rintro ⟨k, _, hk, _⟩
  omega

open Classical in
/-- Main loop correctness, by induction on the number of remaining iterations
`m = n.val - i.val`. -/
theorem loop_main (nums : Slice Std.I64) (B : Int)
    (n i : Std.Usize)
    (hnlen : n.val = nums.val.length)
    (hnn : ∀ j, j < nums.val.length → 0 ≤ xval nums j)
    (hub : ∀ j, j < nums.val.length → xval nums j ≤ B)
    (hn : i.val < n.val) (hnub : n.val ≤ 100000) (hBub : B ≤ 1000000000)
    (ans sm : Std.I64)
    (hsm : sm.val = prefixSum nums i.val) :
    ∃ r : Std.I64, subsequence_sum_or_loop nums ans sm n i = Result.ok r ∧
      (r.val % 2 = max (ans.val % 2)
        (if contrib nums i.val n.val then 1 else 0)) := by
  -- induct on m = n.val - i.val
  obtain ⟨m, hm⟩ : ∃ m, i.val + m = n.val := ⟨n.val - i.val, by omega⟩
  induction m generalizing i ans sm with
  | zero =>
    -- i.val = n.val, loop terminates
    have hieq : i.val = n.val := by omega
    have hi' : ¬ (i < n) := by
      -- i < n iff i.val < n.val
      intro hlt
      have : i.val < n.val := hlt
      omega
    refine ⟨ans, ?_, ?_⟩
    · exact loop_base nums ans sm n i hi'
    · have hcf : ¬ contrib nums i.val n.val := by
        apply contrib_false_of_ge; omega
      rw [if_neg hcf]
      have : ans.val % 2 = 0 ∨ ans.val % 2 = 1 := Int.emod_two_eq_zero_or_one ans.val
      omega
  | succ m ih =>
    -- one iteration
    have hi : i.val < n.val := by omega
    have hin : i < n := hi
    -- value at i
    have hi_len : i.val < nums.val.length := by omega
    have hxw : Slice.index_usize nums i = Result.ok (nums.val.getD i.val 0#i64) :=
      index_usize_eq nums i hi_len
    set xw : Std.I64 := nums.val.getD i.val 0#i64 with hxw_def
    -- bounds on sm and xw
    have hsmnn : 0 ≤ sm.val := by
      rw [hsm]; exact prefixSum_nonneg nums i.val (fun j hj => hnn j (by omega))
    have hxnn : 0 ≤ xw.val := hnn i.val hi_len
    have hxub : xw.val ≤ B := hub i.val hi_len
    have hsmub : sm.val ≤ i.val * B := by
      rw [hsm]; exact prefixSum_le nums i.val B (fun j hj => hnn j (by omega))
        (fun j hj => hub j (by omega))
    -- sum in bounds: 0 ≤ sm.val + xw.val ≤ (i.val+1)*B ≤ ... < 2^63
    have hsum_nn : 0 ≤ sm.val + xw.val := by positivity
    -- bound the sum: need sm.val + xw.val < 2^63 (half of I64 range) for inBounds
    have hBnn : 0 ≤ B := le_trans (hnn 0 (by omega)) (hub 0 (by omega))
    -- I64 inBounds: -2^63 ≤ z < 2^63
    have hnb : Aeneas.Std.IScalar.inBounds Aeneas.Std.IScalarTy.I64 (sm.val + xw.val) := by
      have hnb64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := Aeneas.Std.IScalarTy.I64_numBits_eq
      have h63 : (2 : Int) ^ 63 = 9223372036854775808 := by norm_num
      rw [Aeneas.Std.IScalar.inBounds]
      simp only [hnb64]
      constructor
      · -- -2^63 ≤ sm.val + xw.val
        show -(2 : Int) ^ 63 ≤ sm.val + xw.val
        have : (0 : Int) ≤ sm.val + xw.val := hsum_nn
        nlinarith [h63]
      · -- sm.val + xw.val < 2^63
        show sm.val + xw.val < (2 : Int) ^ 63
        -- sm.val ≤ i.val * B, xw.val ≤ B, so sum ≤ (i.val+1)*B; i.val+1 ≤ n.val ≤ 100000
        have hib : i.val + 1 ≤ 100000 := by omega
        have key : sm.val + xw.val ≤ (i.val + 1) * B := by nlinarith [hsmub, hxub]
        have hbound : ((i.val + 1 : ℕ) : Int) * B ≤ 100000 * 1000000000 := by
          have h1 : ((i.val + 1 : ℕ) : Int) ≤ 100000 := by exact_mod_cast hib
          nlinarith [h1, hBub, hBnn]
        nlinarith [key, hbound, h63]
    obtain ⟨w, hw, hwval⟩ := add_eq_of_inBounds sm xw hnb
    -- index increment in bounds
    have hnumbits : UScalarTy.Usize.numBits = System.Platform.numBits := UScalarTy.Usize_numBits_eq
    have hplatform : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 :=
      System.Platform.numBits_eq
    have hi1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      rw [hnumbits]
      have h32 : 32 ≤ System.Platform.numBits := by rcases hplatform with h | h <;> omega
      have hle : i.val + 1 ≤ 100000 := by omega
      calc i.val + 1 ≤ 100000 := hle
        _ < 2 ^ 17 := by norm_num
        _ ≤ 2 ^ 32 := by
            apply Nat.pow_le_pow_right <;> omega
        _ ≤ 2 ^ System.Platform.numBits := by
            apply Nat.pow_le_pow_right (by norm_num) h32
    set v : Std.Usize := ⟨i.val + 1, hi1⟩ with hv_def
    have hv : i + 1#usize = Result.ok v := usize_succ_ok i hi1
    -- recurse via step
    have hstep : subsequence_sum_or_loop nums ans sm n i =
        subsequence_sum_or_loop nums ((ans ||| xw) ||| w) w n v :=
      loop_step_body nums ans sm n i hin xw hxw w hw v hv
    have hvval : v.val = i.val + 1 := rfl
    -- w.val = prefixSum (i.val + 1)
    have hxw_xval : xw.val = xval nums i.val := rfl
    have hwval_ps : w.val = prefixSum nums (i.val + 1) := by
      rw [hwval, hsm, prefixSum_succ, hxw_xval]
    -- w.val parity facts
    have hwx : xw.val % 2 = xval nums i.val % 2 := by rw [hxw_xval]
    have hwps : w.val % 2 = prefixSum nums (i.val + 1) % 2 := by rw [hwval_ps]
    -- contrib equivalence: contrib nums i.val n.val ↔
    --   (xval_i odd ∨ prefixSum_{i+1} odd) ∨ contrib nums (i+1) n.val
    have hcontrib : contrib nums i.val n.val ↔
        ((xval nums i.val % 2 = 1 ∨ prefixSum nums (i.val + 1) % 2 = 1) ∨
          contrib nums (i.val + 1) n.val) := by
      constructor
      · rintro ⟨k, hk_lo, hk_hi, hk⟩
        rcases Nat.lt_or_ge i.val k with hlt | hge
        · -- k > i.val, so k ≥ i.val + 1, contrib at (i+1)
          exact Or.inr ⟨k, by omega, hk_hi, hk⟩
        · -- k = i.val
          have hkeq : k = i.val := by omega
          subst hkeq
          exact Or.inl hk
      · rintro (h | ⟨k, hk_lo, hk_hi, hk⟩)
        · exact ⟨i.val, le_refl _, by omega, h⟩
        · exact ⟨k, by omega, hk_hi, hk⟩
    -- split on whether the next index is still in range
    rcases Nat.lt_or_ge v.val n.val with hvlt | hvge
    · -- v.val < n.val: recurse via induction hypothesis
      obtain ⟨r, hr_eq, hr_par⟩ := ih v hvlt ((ans ||| xw) ||| w) w
        (by rw [hwval_ps, hvval]) (by rw [hvval]; omega)
      refine ⟨r, ?_, ?_⟩
      · rw [hstep]; exact hr_eq
      · -- parity algebra
        rw [hr_par]
        have hor1 : ((ans ||| xw) ||| w).val % 2 =
            max ((ans ||| xw).val % 2) (w.val % 2) := bit0_or _ _
        have hor2 : (ans ||| xw).val % 2 = max (ans.val % 2) (xw.val % 2) := bit0_or _ _
        rw [hor1, hor2, hwx, hwps, hvval]
        by_cases hc : contrib nums (i.val + 1) n.val
        · have hci : contrib nums i.val n.val := hcontrib.mpr (Or.inr hc)
          rw [if_pos hci, if_pos hc]; omega
        · by_cases hl : xval nums i.val % 2 = 1 ∨ prefixSum nums (i.val + 1) % 2 = 1
          · have hci : contrib nums i.val n.val := hcontrib.mpr (Or.inl hl)
            rw [if_pos hci, if_neg hc]; omega
          · have hci : ¬ contrib nums i.val n.val :=
              fun h => hl (Or.resolve_right (hcontrib.mp h) hc)
            rw [if_neg hci, if_neg hc]; omega
    · -- v.val ≥ n.val, so v.val = n.val: loop terminates at v
      have hv_eq : v.val = n.val := by omega
      have hv_notlt : ¬ (v < n) := by
        intro hlt; have : v.val < n.val := hlt; omega
      refine ⟨((ans ||| xw) ||| w), ?_, ?_⟩
      · rw [hstep]; exact loop_base nums ((ans ||| xw) ||| w) w n v hv_notlt
      · -- the goal RHS uses `contrib nums i.val n.val`
        have hor1 : ((ans ||| xw) ||| w).val % 2 =
            max ((ans ||| xw).val % 2) (w.val % 2) := bit0_or _ _
        have hor2 : (ans ||| xw).val % 2 = max (ans.val % 2) (xw.val % 2) := bit0_or _ _
        rw [hor1, hor2, hwx, hwps]
        -- contrib nums i.val n.val ↔ left disjunct (contrib (i+1) false since i+1 = v.val = n.val)
        have hcfalse : ¬ contrib nums (i.val + 1) n.val := by
          apply contrib_false_of_ge; omega
        by_cases hl : xval nums i.val % 2 = 1 ∨ prefixSum nums (i.val + 1) % 2 = 1
        · have hci : contrib nums i.val n.val := hcontrib.mpr (Or.inl hl)
          rw [if_pos hci]; omega
        · have hci : ¬ contrib nums i.val n.val :=
            fun h => hl (Or.resolve_right (hcontrib.mp h) hcfalse)
          rw [if_neg hci]; omega

/-- `xval` agrees with the `getD` of the underlying list. -/
theorem xval_eq_getD (nums : Slice Std.I64) (k : ℕ) :
    xval nums k = (nums.val.getD k 0#i64).val := rfl

/-- The length of `Slice.len` as a natural number is the underlying list length. -/
theorem slen_val (nums : Slice Std.I64) :
    (Slice.len nums).val = nums.val.length := rfl

/-- The full correctness statement for bit 0 (parity), phrased with the
underlying list `getD` (avoiding `vals`/`nthBit` which live in the spec file). -/
theorem spec_9_aux (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (nums.val.getD i 0#i64).val ∧ (nums.val.getD i 0#i64).val ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = Result.ok r →
      (r.val % 2 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (nums.val.getD i 0#i64).val % 2 = 1) := by
  classical
  intro r hr
  have hrw : subsequence_sum_or_loop nums 0#i64 0#i64 (Slice.len nums) 0#usize
      = Result.ok r := hr
  have hnn : ∀ j, j < nums.val.length → 0 ≤ xval nums j := by
    intro j hj
    rw [xval_eq_getD]; exact (hbdd j hj).1
  have hub : ∀ j, j < nums.val.length → xval nums j ≤ (1000000000 : Int) := by
    intro j hj
    rw [xval_eq_getD]; exact (hbdd j hj).2
  have hn : (0#usize : Std.Usize).val < (Slice.len nums).val := by
    rw [slen_val]; show 0 < _; omega
  have hnub : (Slice.len nums).val ≤ 100000 := by rw [slen_val]; exact hn2
  have hBub : (1000000000 : Int) ≤ 1000000000 := le_refl _
  have hsm : (0#i64 : Std.I64).val = prefixSum nums (0 : ℕ) := by
    rw [prefixSum_zero]; rfl
  obtain ⟨r', hr'_eq, hr'_par⟩ :=
    loop_main nums (1000000000 : Int) (Slice.len nums) 0#usize
      (by rw [slen_val]) hnn hub hn hnub hBub 0#i64 0#i64 hsm
  have hfun : subsequence_sum_or nums = Result.ok r' := hr'_eq
  have hrr : r = r' := by
    have heq : Result.ok r = Result.ok r' := hrw.symm.trans hfun
    simp only [Result.ok.injEq] at heq
    exact heq
  subst hrr
  -- 0#i64 % 2 = 0
  have h0 : (0#i64 : Std.I64).val % 2 = 0 := rfl
  -- now: r.val % 2 = max 0 (if contrib nums 0 (len) then 1 else 0)
  rw [hr'_par, h0]
  -- contrib equivalence to ∃ k < len, xval odd
  have hlen : (0 : ℕ) ≤ nums.val.length := Nat.zero_le _
  have hequiv : contrib nums 0 (Slice.len nums).val ↔
      (∃ k, k < (Slice.len nums).val ∧ xval nums k % 2 = 1) := by
    have hpe := exists_parity_equiv nums (Slice.len nums).val (le_of_eq (slen_val nums).symm)
    rw [← hpe]
    constructor
    · rintro ⟨k, _, hk, hk2⟩
      exact ⟨k, hk, hk2⟩
    · rintro ⟨k, hk, hk2⟩
      exact ⟨k, Nat.zero_le _, hk, hk2⟩
  have hfinal : (∃ k, k < (Slice.len nums).val ∧ xval nums k % 2 = 1) ↔
      (∃ i : ℕ, i < nums.val.length ∧ (nums.val.getD i 0#i64).val % 2 = 1) := by
    constructor
    · rintro ⟨k, hk, hk2⟩
      exact ⟨k, by rw [slen_val] at hk; exact hk, by rw [← xval_eq_getD]; exact hk2⟩
    · rintro ⟨i, hi, hi2⟩
      exact ⟨i, by rw [slen_val]; exact hi, by rw [xval_eq_getD]; exact hi2⟩
  -- case split directly on the condition appearing in the goal
  set c : Prop := contrib nums ((0#usize : Std.Usize).val) (Slice.len nums).val with hc_def
  by_cases hc : c
  · rw [if_pos hc]
    have hex : ∃ i : ℕ, i < nums.val.length ∧ (nums.val.getD i 0#i64).val % 2 = 1 :=
      hfinal.mp (hequiv.mp hc)
    exact iff_of_true (by norm_num) hex
  · rw [if_neg hc]
    have hex : ¬ ∃ i : ℕ, i < nums.val.length ∧ (nums.val.getD i 0#i64).val % 2 = 1 := by
      intro h; exact hc (hequiv.mpr (hfinal.mpr h))
    exact iff_of_false (by norm_num) hex

end Aegis.SpecHelpers.SubsequenceSumOr

end -- Aegis.SubsequenceSumOr.Dev.SubseqSumOr

/-!
# Specifications of `Aegis.SubsequenceSumOr.subsequence_sum_or`

LeetCode problem `bitwise-or-of-all-subsequence-sums`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.SubsequenceSumOr

namespace AegisSpec.SubsequenceSumOr

def vals (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

def total (nums : Slice Std.I64) : Int := (vals nums).sum

def subsetSum (nums : Slice Std.I64) (S : Finset ℕ) : Int :=
  ∑ i ∈ S, (vals nums).getD i 0

def nthBit (x : Int) (b : ℕ) : Int := (x / 2 ^ b) % 2

def ior (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)

/-- Let T = sum_{i=0}^{n-1} nums[i]. For each subset S of the index set {0,...,n-1}, define sum(S) = sum_{i in S} nums[i], with the empty subset giving 0. The function returns a result r such that r >= 0 and, for every integer b with 0 <= b < 63, the b-th bit of r (that is, floor(r / 2^b) mod 2) is 1 if and only if there exists a subset S of {0,...,n-1} for which the b-th bit of sum(S) is 1. Equivalently, r is the bitwise OR of all values sum(S) over all subsets S of indices.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_1 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the input satisfies the preconditions, the function returns a result r; it never fails (no panic, no out-of-bounds access, and no signed 64-bit overflow).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_2 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_3 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if 2^b > T where T = sum_{i=0}^{n-1} nums[i], then the b-th bit of r is 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_4 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0) := by
  sorry

/-- Whenever the function returns a result r, if nums[i] = 0 for every i with 0 <= i < n, then r = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_5 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0) := by
  sorry

/-- Whenever the function returns a result r, if n = 1, then r = nums[0].
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_6 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0) := by
  sorry

/-- Whenever the function returns a result r, for every subset S of {0,...,n-1}, if sum(S) = sum_{i in S} nums[i], then (sum(S) | r) = r; equivalently, every bit that is 1 in sum(S) is also 1 in r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_7 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1) := by
  sorry

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if the b-th bit of r is 1, then there exists a subset S of {0,...,n-1} such that the b-th bit of sum(S) = sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_8 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1) := by
  sorry

/-- Whenever the function returns a result r, the 0-th bit of r is 1 if and only if there exists an index i with 0 <= i < n such that nums[i] is odd (nums[i] mod 2 = 1).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_9 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1) := by
  -- rewrite `vals`/`nthBit` in terms of the underlying list
  have hval_getD : ∀ i : ℕ, (vals nums).getD i 0 = (nums.val.getD i 0#i64).val := by
    intro i
    have h := List.getD_map (l := nums.val) (d := (0#i64 : Std.I64))
      (n := i) (f := fun x : Std.I64 => x.val)
    simpa [vals] using h
  -- reduce nthBit at 0 to parity
  have hnthBit : ∀ x : Int, nthBit x 0 = x % 2 := by
    intro x; simp [nthBit]
  -- convert the hypotheses and goal to the `getD` form used by `spec_9_aux`
  have hbdd' : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (nums.val.getD i 0#i64).val ∧ (nums.val.getD i 0#i64).val ≤ 1000000000 := by
    intro i hi
    have := hbdd i hi
    rw [hval_getD] at this
    exact this
  intro r hr
  rw [hnthBit]
  have hgoal := Aegis.SpecHelpers.SubsequenceSumOr.spec_9_aux nums hn1 hn2 hbdd' r hr
  simp only [hval_getD]
  exact hgoal

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 1 <= k < 63, if every nums[i] is divisible by 2^k (that is, nums[i] mod 2^k = 0 for all i with 0 <= i < n), then r mod 2^k = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_10 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0) := by
  sorry

/-- Whenever the function returns a result r, for every index j with 0 <= j < n and nums[j] = 0, and for every integer b with 0 <= b < 63, the b-th bit of r is 1 if and only if there exists a subset S of {0,...,n-1} \ {j} such that the b-th bit of sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_11 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the function returns a result r, if n = 2, then r = nums[0] | nums[1] | (nums[0] + nums[1]), where | denotes bitwise OR.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_12 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0) := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0)) := by
  sorry

/-- Let p be any permutation of {0,...,n-1}, and define nums' by nums'[i] = nums[p(i)]. If the function returns r on nums and returns r' on nums', then r = r'. Equivalently, the result depends only on the multiset of values in nums, not on their order.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. -/
theorem spec_13 (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')) :
    ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')), ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val) := by
  sorry

end AegisSpec.SubsequenceSumOr
