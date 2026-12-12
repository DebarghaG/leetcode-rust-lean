import Aegis.DigitCount.Code.Funs

/-
Proof of `spec_7` (check-if-number-has-equal-digit-count-and-digit-value).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.DigitCount.digit_count`

LeetCode problem `check-if-number-has-equal-digit-count-and-digit-value`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.DigitCount

namespace AegisSpec.DigitCount

open Aegis.DigitCount (digit_count)

def byteAt (l : List Std.U8) (i : Nat) : Nat := (l.getD i 0#u8).val

def countOf (l : List Std.U8) (b : Nat) : Nat := (l.filter (fun x => x.val = b)).length

def occursIn (l : List Std.U8) (b : Nat) : Prop := ∃ x ∈ l, x.val = b

def countOfSpec (l : List Std.U8) (b : Nat) : Nat := (l.filter (fun x => x.val = b)).length

/-- The function returns a result r (it does not fail). For each i with 0 <= i < n, let cnt(i) be the number of indices j with 0 <= j < n and num[j] = 48 + i. Then r = true if and only if for every i with 0 <= i < n, cnt(i) = num[i] - 48.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57 (each byte is an ASCII decimal digit). -/
theorem spec_1 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔ ∀ i, i < num.val.length →
        countOf num.val (48 + i) = byteAt num.val i - 48) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔ ∀ i, i < num.val.length →
        countOf num.val (48 + i) = byteAt num.val i - 48)) := by
  sorry

/-- The function returns a result r; it does not panic, overflow, or go out of bounds.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57 (each byte is an ASCII decimal digit). -/
theorem spec_2 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r) := by
  sorry

/-- The function returns a result r with r = false.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 1, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_3 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 1)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧ r = false := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 1)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧ r = false) := by
  sorry

/-- The function returns a result r, and r = true if and only if the byte sequence num is exactly [49, 50, 49, 48] (the ASCII codes of "1210") or [50, 48, 50, 48] (the ASCII codes of "2020").
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 4, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_4 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 4)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [49#u8, 50#u8, 49#u8, 48#u8] ∨
        num.val = [50#u8, 48#u8, 50#u8, 48#u8]) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 4)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [49#u8, 50#u8, 49#u8, 48#u8] ∨
        num.val = [50#u8, 48#u8, 50#u8, 48#u8])) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every i with 0 <= i < n, the numeric value num[i] - 48 is at most n.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_5 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → byteAt num.val i - 48 ≤ num.val.length := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → byteAt num.val i - 48 ≤ num.val.length) := by
  sorry

/-- Whenever the function returns a result r with r = true, the sum over i = 0 to n-1 of (num[i] - 48) equals the number of indices j with 0 <= j < n and (num[j] - 48) < n.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_6 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      (∑ i ∈ Finset.range num.val.length, (byteAt num.val i - 48)) =
        ((List.range num.val.length).filter
          (fun j => byteAt num.val j - 48 < num.val.length)).length := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      (∑ i ∈ Finset.range num.val.length, (byteAt num.val i - 48)) =
        ((List.range num.val.length).filter
          (fun j => byteAt num.val j - 48 < num.val.length)).length) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every i with 0 <= i < n, the ASCII character 48+i occurs at least once in num if and only if num[i] != 48.
  Preconditions: Let n = len(num). Assume 1 <= n <= 10 and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
-- ===================== Helper lemmas (inline from Dev/Test.lean) =====================

theorem lift_eq_ok {α : Type} (x : α) : (lift x : Result α) = ok x := rfl

theorem ret_inj_bool {a b : Bool} (h : ok a = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  have hinj := Data.Coinductive.ITree.fold_injective (R := Bool) (E := RustEffect)
  have h2 : Data.Coinductive.ITreeF.ret a = Data.Coinductive.ITreeF.ret b := hinj h
  injection h2

theorem index_usize_getElem? (v : Slice Std.U8) (i : Usize) :
    (v[i]? : Option Std.U8) = (v.val[(i : ℕ)]?) := by
  unfold Aeneas.Std.instGetElem?SliceUsizeLtNatValLengthVal
  rfl

theorem index_usize_eq_inrange (v : Slice Std.U8) (i : Usize)
    (h : (i : ℕ) < v.val.length) :
    Slice.index_usize v i = ok (v.val.getD (i : ℕ) (⟨0, by norm_num⟩ : Std.U8)) := by
  unfold Slice.index_usize
  rw [index_usize_getElem?]
  have hb : (i : ℕ) < v.val.length := h
  have : v.val[(i : ℕ)]? = some (v.val.getD (i : ℕ) (⟨0, by norm_num⟩ : Std.U8)) := by
    rw [List.getElem?_eq_getElem hb, List.getD_eq_getElem v.val _ hb]
  rw [this]

theorem cMax_u8_ge_one : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
  show (1:ℕ) ≤ UScalar.rMax UScalarTy.U32
  unfold UScalar.rMax; decide

set_option maxRecDepth 100000 in
theorem usize_add_one (j : Std.Usize) (h : (j.val + 1) < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    (j + (Std.Usize.ofNat 1 cMax_u8_ge_one : Std.Usize))
      = ok (⟨j.val + 1, h⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add j (Std.Usize.ofNat 1 cMax_u8_ge_one) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize (j.val + (Std.Usize.ofNat 1 cMax_u8_ge_one).val) = true := by
    simp only [UScalar.check_bounds]
    exact decide_eq_true_eq.mpr h
  rw [dite_eq_left hb]
  rfl

theorem i64_one_bounds : IScalar.cMin IScalarTy.I64 ≤ (1:ℤ) ∧ (1:ℤ) ≤ IScalar.cMax IScalarTy.I64 := by
  have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by rfl
  have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by rfl
  rw [hmin, hmax]
  refine ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 100000 in
theorem i64_add_one (count : Std.I64)
    (hlo : -(2^63 : ℤ) ≤ count.val + 1) (hhi : count.val + 1 ≤ 2^63 - 1) :
    (count + (Std.I64.ofInt 1 i64_one_bounds : Std.I64))
      = ok (Std.I64.ofInt (count.val + 1)
            (by have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by rfl
                have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by rfl
                rw [hmin, hmax]; constructor <;> omega)) := by
  show Aeneas.Std.IScalar.add count (Std.I64.ofInt 1 i64_one_bounds) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (count.val + (Std.I64.ofInt 1 i64_one_bounds).val) = true := by
    simp only [IScalar.check_bounds]
    rw [show IScalarTy.numBits IScalarTy.I64 = 64 from rfl]
    refine decide_eq_true_eq.mpr ⟨?_, ?_⟩ <;> push_cast <;> simp <;> omega
  rw [dite_eq_left hb]
  rfl

theorem loop_step (num : Slice Std.U8) (n : Std.Usize) (i : Std.Usize) :
    digit_count_loop0 num n i = (do
      let r ← digit_count_loop0.body num n i
      match r with
        | ControlFlow.cont i1 => digit_count_loop0 num n i1
        | ControlFlow.done b => ok b) := by
  conv_lhs => rw [digit_count_loop0]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  match r with
  | ControlFlow.cont x => rfl
  | ControlFlow.done b => rfl

theorem inner_step (num : Slice Std.U8) (n : Std.Usize) (target : Std.U8)
    (count : Std.I64) (j : Std.Usize) :
    digit_count_loop0_loop0 num n target count j = (do
      let r ← digit_count_loop0_loop0.body num n target count j
      match r with
        | ControlFlow.cont (c1, j1) => digit_count_loop0_loop0 num n target c1 j1
        | ControlFlow.done (c) => ok c) := by
  conv_lhs => rw [digit_count_loop0_loop0]
  unfold Aeneas.Std.loop
  congr 1
  funext r
  match r with
  | ControlFlow.cont (x) => rfl
  | ControlFlow.done (x) => rfl

def cleanCount (l : List Std.U8) (target : Std.U8) : Nat → Nat → Int
  | j, n => if j < n then (if l.getD j 0#u8 = target then 1 else 0) + cleanCount l target (j+1) n else 0

theorem inner_body_step_lt (num : Slice Std.U8) (n : Std.Usize) (target : Std.U8)
    (count : Std.I64) (j : Std.Usize) (hjn : (j:ℕ) < n.val)
    (hj : (j:ℕ) < num.val.length)
    (hcb_hi : (count.val + 1) ≤ 2^63 - 1)
    (hcb_lo : -(2^63 : ℤ) ≤ count.val + 1)
    (jbd : (j.val + 1) < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    digit_count_loop0_loop0.body num n target count j =
      ok (ControlFlow.cont
          ((if (num.val.getD (j:ℕ) (⟨0, by norm_num⟩ : Std.U8)) = target
            then Std.I64.ofInt (count.val + 1)
              (by have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
                  have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
                  rw [hmin, hmax]; exact ⟨hcb_lo, hcb_hi⟩) else count),
           (⟨j.val + 1, jbd⟩ : Std.Usize))) := by
  unfold digit_count_loop0_loop0.body
  have hjn' : j < n := hjn
  rw [if_pos hjn']
  rw [index_usize_eq_inrange num j hj]
  rw [Std.pure_bind]
  by_cases h : (num.val.getD (j:ℕ) (⟨0, by norm_num⟩ : Std.U8)) = target
  · rw [if_pos h]
    rw [i64_add_one count hcb_lo hcb_hi]
    rw [Std.pure_bind]
    rw [usize_add_one j jbd]
    rw [Std.pure_bind]
    congr 1
    rw [if_pos h]
  · rw [if_neg h]
    rw [Std.pure_bind]
    rw [usize_add_one j jbd]
    rw [Std.pure_bind]
    rw [if_neg h]

def cleanCountN (l : List Std.U8) (target : Std.U8) : Nat → Nat → Nat
  | j, n => if j < n then (if l.getD j 0#u8 = target then 1 else 0) + cleanCountN l target (j+1) n else 0

theorem cleanCountN_rec (l : List Std.U8) (target : Std.U8) (j n : Nat) (h : j < n) :
    cleanCountN l target j n = (if l.getD j 0#u8 = target then 1 else 0) + cleanCountN l target (j+1) n := by
  conv_lhs => rw [cleanCountN]
  rw [if_pos h]

theorem numBits_u8_ge_four : 4 ≤ UScalarTy.numBits UScalarTy.Usize := by
  show 4 ≤ (System.Platform.numBits : ℕ)
  unfold System.Platform.numBits
  obtain ⟨k, hk⟩ := System.Platform.getNumBits ()
  show 4 ≤ k
  rcases hk with hk | hk <;> omega

def i64nat (k : ℕ) (h : k ≤ 2^63 - 1) : Std.I64 :=
  Std.I64.ofInt (k : ℤ) (by
    have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
    have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
    rw [hmin, hmax]; constructor <;> push_cast <;> omega)

theorem i64nat_val (k : ℕ) (h : k ≤ 2^63 - 1) :
    (i64nat k h).val = (k : ℤ) := by
  unfold i64nat
  exact Std.IScalar.ofInt_val_eq _

theorem inner_char (num : Slice Std.U8) (n : Std.Usize) (target : Std.U8)
    (hlen : (n:ℕ) ≤ num.val.length) (hlen_hi : num.val.length ≤ 10) :
    ∀ (m : ℕ) (count : Std.I64) (j : Std.Usize),
      (n:ℕ) - (j:ℕ) = m → (j:ℕ) ≤ (n:ℕ) →
      (0 ≤ count.val) → (count.val ≤ (j:ℕ)) →
      (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) ≤ 2^63 - 1 →
      ∀ hb : (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) ≤ 2^63 - 1,
      digit_count_loop0_loop0 num n target count j
        = ok (i64nat (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) hb) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro count j hmn hjle hc0 hccount hbound hb
    by_cases hjn : (j:ℕ) < (n:ℕ)
    · have hjlen : (j:ℕ) < num.val.length := lt_of_lt_of_le hjn hlen
      have hjn' : j < n := hjn
      have jbd : (j.val + 1) < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have h1 : (j:ℕ) + 1 ≤ 11 := by omega
        have h2 : (11:ℕ) < 2^4 := by norm_num
        have h3 : 2^4 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) numBits_u8_ge_four
        omega
      have hbt : count.val = (count.val.toNat : ℤ) := (Int.toNat_of_nonneg hc0).symm
      have hcN_nonneg : (0:ℤ) ≤ (cleanCountN num.val target (j:ℕ) (n:ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hcb_hi : (count.val + 1) ≤ 2^63 - 1 := by
        have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
        have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
        have hcj : count.val ≤ (j:ℕ) := hccount
        have : (j:ℕ) ≤ 10 := by omega
        have hcv : count.val ≤ 10 := by omega
        have : (11:ℤ) ≤ 2^63 - 1 := by norm_num
        omega
      have hcb_lo : -(2^63 : ℤ) ≤ count.val + 1 := by
        have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
        omega
      have hjn_n : (j:ℕ) < (n:ℕ) := hjn
      have hzero : (0#u8 : Std.U8) = (⟨0, by norm_num⟩ : Std.U8) := rfl
      have hcc_rec : cleanCountN num.val target (j:ℕ) (n:ℕ)
          = (if num.val.getD (j:ℕ) (⟨0, by norm_num⟩ : Std.U8) = target then 1 else 0)
            + cleanCountN num.val target ((j:ℕ)+1) (n:ℕ) := by
        rw [cleanCountN_rec num.val target (j:ℕ) (n:ℕ) hjn_n, hzero]
      rw [inner_step, inner_body_step_lt num n target count j hjn' hjlen hcb_hi hcb_lo jbd]
      rw [Std.pure_bind]
      by_cases h : (num.val.getD (j:ℕ) (⟨0, by norm_num⟩ : Std.U8)) = target
      · rw [if_pos h]
        set countIf : Std.I64 := Std.I64.ofInt (count.val + 1)
          (by have hmin : IScalar.cMin IScalarTy.I64 = -(2^63) := by decide
              have hmax : IScalar.cMax IScalarTy.I64 = 2^63 - 1 := by decide
              rw [hmin, hmax]; exact ⟨hcb_lo, hcb_hi⟩) with hcountIf
        have hv : countIf.val = count.val + 1 := by
          rw [hcountIf]; exact Std.IScalar.ofInt_val_eq _
        have htn2 : countIf.val.toNat = count.val.toNat + 1 := by rw [hv]; omega
        have hbound' : (countIf.val.toNat + cleanCountN num.val target ((j:ℕ)+1) (n:ℕ)) ≤ 2^63 - 1 := by
          have hb2 : count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ) ≤ 2^63 - 1 := hbound
          rw [hcc_rec, if_pos h] at hb2
          omega
        have hjv : ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) = (j:ℕ) + 1 := rfl
        have hjle' : ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) ≤ (n:ℕ) := by omega
        have hc0' : (0:ℤ) ≤ countIf.val := by rw [hv]; omega
        have hccount' : countIf.val ≤ ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) := by rw [hv, hjv]; omega
        have hlt1 : (n:ℕ) - ((j:ℕ)+1) < m := by omega
        have hIH := IH ((n:ℕ) - ((j:ℕ)+1)) hlt1 countIf ⟨(j:ℕ)+1, jbd⟩
          (by show (n:ℕ) - ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) = (n:ℕ) - ((j:ℕ)+1); rfl)
          hjle' hc0' hccount' hbound' hbound'
        have hjv : ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) = (j:ℕ) + 1 := rfl
        show digit_count_loop0_loop0 num n target countIf ⟨(j:ℕ)+1, jbd⟩ = _
        rw [hIH]
        congr 1
        apply Std.IScalar.val_eq_imp
        rw [i64nat_val, i64nat_val]
        push_cast
        rw [htn2, hcc_rec, if_pos h, hjv]
        omega
      · rw [if_neg h]
        set countIf : Std.I64 := count with hcountIf
        have hbound' : (countIf.val.toNat + cleanCountN num.val target ((j:ℕ)+1) (n:ℕ)) ≤ 2^63 - 1 := by
          have hb2 : count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ) ≤ 2^63 - 1 := hbound
          rw [hcc_rec, if_neg h] at hb2
          rw [hcountIf]; omega
        have hjv : ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) = (j:ℕ) + 1 := rfl
        have hjle' : ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) ≤ (n:ℕ) := by omega
        have hc0' : (0:ℤ) ≤ countIf.val := by rw [hcountIf]; omega
        have hccount' : countIf.val ≤ ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) := by
          have : countIf.val ≤ (j:ℕ) := by rw [hcountIf]; exact hccount
          rw [hjv]; omega
        have hlt1 : (n:ℕ) - ((j:ℕ)+1) < m := by omega
        have hIH := IH ((n:ℕ) - ((j:ℕ)+1)) hlt1 countIf ⟨(j:ℕ)+1, jbd⟩
          (by show (n:ℕ) - ((⟨(j:ℕ)+1, jbd⟩ : Std.Usize) : ℕ) = (n:ℕ) - ((j:ℕ)+1); rfl)
          hjle' hc0' hccount' hbound' hbound'
        show digit_count_loop0_loop0 num n target countIf ⟨(j:ℕ)+1, jbd⟩ = _
        rw [hIH]
        congr 1
        apply Std.IScalar.val_eq_imp
        rw [i64nat_val, i64nat_val]
        push_cast
        rw [hcc_rec, if_neg h, hjv, hcountIf]
        omega
    · have hjeqn : (j:ℕ) = (n:ℕ) := le_antisymm hjle (by omega)
      have hjn' : ¬ (j < n) := by
        intro hc
        have : (j:ℕ) < (n:ℕ) := hc
        omega
      rw [inner_step]
      have hc : cleanCountN num.val target (j:ℕ) (n:ℕ) = 0 := by
        unfold cleanCountN
        rw [if_neg (by omega : ¬ (j:ℕ) < (n:ℕ))]
      unfold digit_count_loop0_loop0.body
      rw [if_neg hjn', Std.pure_bind]
      show ok count = ok (i64nat (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) hb)
      congr 1
      have hval : (count = i64nat (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) hb) := by
        have hv : count.val = (i64nat (count.val.toNat + cleanCountN num.val target (j:ℕ) (n:ℕ)) hb).val := by
          rw [i64nat_val, hc]
          simp only [add_zero]
          exact (Int.toNat_of_nonneg hc0).symm
        exact Std.IScalar.val_eq_imp count _ hv
      exact hval

def numOcc (l : List Std.U8) (target : Nat) (j n : Nat) : Nat :=
  ((l.drop j).take (n - j)).countP (fun x => x.val = target)

theorem cleanCountN_eq_numOcc (l : List Std.U8) (target : Std.U8) (htarget : target.val ≠ 0)
    (j n : Nat) (h : j ≤ n) :
    cleanCountN l target j n = numOcc l target.val j n := by
  induction hgap : (n - j) using Nat.strong_induction_on generalizing j n with
  | _ hgap IH =>
    by_cases hjn : j < n
    · have hrec := cleanCountN_rec l target j n hjn
      have hgap2 : n - (j+1) < n - j := by omega
      have hrec2 := IH (n - (j+1)) (by rw [← hgap]; exact hgap2) (j+1) n (by omega) rfl
      rw [hrec, hrec2]
      unfold numOcc
      by_cases hjl : j < l.length
      · rw [List.drop_eq_getElem_cons hjl]
        have hgetD : l.getD j (0#u8) = l[j] := by
          rw [List.getD_eq_getElem _ _ hjl]
        rw [hgetD]
        have h1 : n - j = (n - (j+1)) + 1 := by omega
        rw [h1, List.take_succ_cons, List.countP_cons]
        by_cases hc : l[j].val = target.val
        · have heq : l[j] = target := by
            exact UScalar.val_eq_imp_iff.mpr hc
          rw [if_pos heq, if_pos (by simp [hc])]; ring
        · have heq : l[j] ≠ target := by
            intro heqv; apply hc; rw [heqv]
          rw [if_neg heq, if_neg (by simp [hc])]; ring
      · have hdrop : l.drop j = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]
        have hgetD : l.getD j (0#u8) = (⟨0, by norm_num⟩ : Std.U8) := by
          rw [List.getD_eq_default _ _ (by omega)]
          rfl
        rw [hgetD]
        have hdrop2 : l.drop (j+1) = [] := List.drop_eq_nil_of_le (by omega)
        have hzero : ((⟨0, by norm_num⟩ : Std.U8) : ℕ) = 0 := rfl
        have hne : (⟨0, by norm_num⟩ : Std.U8) ≠ target := by
          intro heq; apply htarget
          have hval := congrArg (fun u : Std.U8 => (u : ℕ)) heq
          rw [hzero] at hval
          exact hval.symm
        rw [if_neg hne, zero_add, hdrop2, List.take_nil, List.countP_nil, List.take_nil, List.countP_nil]
    · have hjn' : j = n := by omega
      subst hjn'
      simp [cleanCountN, numOcc]

theorem cleanCountN_zero_eq_countOf (l : List Std.U8) (target : Std.U8) (htarget : target.val ≠ 0) :
    cleanCountN l target 0 l.length = countOfSpec l target.val := by
  rw [cleanCountN_eq_numOcc l target htarget 0 l.length (Nat.zero_le _)]
  unfold numOcc countOfSpec
  rw [List.drop_zero, Nat.sub_zero, List.take_length, List.countP_eq_length_filter]

theorem cast_u8_val (i : Std.Usize) :
    ((UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i : Std.U8) : ℕ) = (i : ℕ) % 256 := by
  unfold UScalar.cast
  show (BitVec.zeroExtend (UScalarTy.numBits UScalarTy.U8) i.bv).toNat = _
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  rfl

theorem hcast_i64_val (x : Std.U8) :
    ((UScalar.hcast (src_ty := UScalarTy.U8) (tgt_ty := IScalarTy.I64) x : Std.I64) : ℤ) = (x.val : ℤ) := by
  unfold UScalar.hcast
  show (((BitVec.zeroExtend _ x.bv).toInt) : ℤ) = _
  rw [BitVec.zeroExtend_eq_setWidth]
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  have hv : (BitVec.setWidth IScalarTy.I64.numBits x.bv).toNat = x.bv.toNat :=
    BitVec.toNat_setWidth_of_le (by rw [hnb]; norm_num)
  have hlt : 2 * (BitVec.setWidth IScalarTy.I64.numBits x.bv).toNat
      < 2 ^ IScalarTy.I64.numBits := by
    rw [hv, hnb]
    have hx : x.bv.toNat < 256 := by
      have := x.bv.isLt
      simpa using this
    have h64 : (256 : ℕ) ≤ 2 ^ 64 := by norm_num
    omega
  rw [BitVec.toInt_eq_toNat_of_lt hlt, hv]
  show (x.bv.toNat : ℤ) = (x.val : ℤ)
  rfl

theorem u8_add_val (a b : Std.U8) (h : a.val + b.val < 256) :
    (a + b : Result Std.U8) = ok (⟨a.val + b.val, by
      have : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
      rw [this]; exact h⟩ : Std.U8) := by
  show Aeneas.Std.UScalar.add a b = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have h8 : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
  have hb : decide (a.val + b.val < 2 ^ UScalarTy.numBits UScalarTy.U8) = true := by
    rw [h8]
    exact decide_eq_true_eq.mpr h
  rw [dite_eq_left hb]
  rfl

theorem u8_sub_val (a : Std.U8) (h : 48 ≤ a.val) :
    (a - (48#u8 : Std.U8) : Result Std.U8)
      = ok (⟨a.val - 48, by
        have hb : a.val < 256 := by have := a.bv.isLt; simpa using this
        have : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
        rw [this]; omega⟩ : Std.U8) := by
  show Aeneas.Std.UScalar.sub a (48#u8) = _
  unfold Aeneas.Std.UScalar.sub
  have hlt : ¬ ((a : ℕ) < ((48#u8 : Std.U8) : ℕ)) := by
    show ¬ (a.val < 48)
    omega
  rw [if_neg hlt]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show (BitVec.ofNat UScalarTy.U8.numBits (a.val - (48#u8 : Std.U8).val)).toNat = a.val - 48
  have h48 : (48#u8 : Std.U8).val = 48 := rfl
  have hb : a.val < 256 := by have := a.bv.isLt; simpa using this
  have hnb : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
  show (a.val - 48) % 2 ^ UScalarTy.numBits UScalarTy.U8 = a.val - 48
  rw [hnb]
  omega

theorem outer_body_step (num : Slice Std.U8) (n : Std.Usize) (i : Std.Usize)
    (hin : i < n) (hil : (i : ℕ) < num.val.length)
    (iitol : (i:ℕ) < 208)
    (ibd : (i.val + 1) < 2 ^ UScalarTy.numBits UScalarTy.Usize) :
    digit_count_loop0.body num n i =
      ((48#u8 + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i) : Result Std.U8) >>= fun target =>
        (digit_count_loop0_loop0 num n target
              0#i64 0#usize) >>= fun count =>
          (ok (num.val.getD (i:ℕ) (⟨0, by norm_num⟩ : Std.U8)) : Result Std.U8) >>= fun i2 =>
            (i2 - (48#u8 : Std.U8)) >>= fun i3 =>
              (ok (UScalar.hcast (src_ty := UScalarTy.U8) (tgt_ty := IScalarTy.I64) i3) : Result (Std.I64)) >>= fun expected =>
                (if count != expected then
                    (pure (ControlFlow.done false) : Result (ControlFlow Std.Usize Bool))
                  else
                    (pure (ControlFlow.cont (⟨i.val + 1, ibd⟩ : Std.Usize)) :
                      Result (ControlFlow Std.Usize Bool)))) := by
  have hcastval : ((UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i : Std.U8)).val = (i:ℕ) := by
    rw [cast_u8_val]; omega
  have hi256 : (i:ℕ) < 256 := by omega
  have h48bv : ((48#u8 : Std.U8)).val = 48 := rfl
  have hadd : (48#u8 + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i) : Result Std.U8)
      = ok (⟨48 + (i:ℕ), by
          have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
          rw [h]; omega⟩ : Std.U8) := by
    have hlt : (48#u8 : Std.U8).val + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i).val < 256 := by
      rw [hcastval, h48bv]; omega
    rw [u8_add_val (48#u8) (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i) hlt]
    apply congrArg
    apply UScalar.val_eq_imp_iff.mpr
    show (48#u8 : Std.U8).val + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i).val = 48 + (i:ℕ)
    rw [hcastval, h48bv]
  unfold digit_count_loop0.body
  rw [if_pos hin]
  refine Eq.trans (bind_tc_ok (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) i)
      (fun i1 => (48#u8 + i1 : Result Std.U8) >>= fun target =>
        (digit_count_loop0_loop0 num n target 0#i64 0#usize) >>= fun count =>
          (Slice.index_usize num i) >>= fun i2 =>
            (i2 - (48#u8 : Std.U8)) >>= fun i3 =>
              (lift (UScalar.hcast (src_ty := UScalarTy.U8) (tgt_ty := IScalarTy.I64) i3) : Result (Std.I64)) >>= fun expected =>
                (if count != expected then
                    (ok (ControlFlow.done false) : Result (ControlFlow Std.Usize Bool))
                  else
                    ((i + 1#usize : Result Std.Usize) >>= fun i4 =>
                     ok (ControlFlow.cont i4))))) ?_
  rw [hadd]
  rw [index_usize_eq_inrange num i hil]
  simp only [bind_tc_ok]
  simp only [lift_eq_ok, bind_tc_ok]
  rw [usize_add_one i ibd]
  simp only [bind_tc_ok]
  rfl

theorem inner_count_zero (num : Slice Std.U8) (n : Std.Usize) (target : Std.U8)
    (hlen : (n:ℕ) ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (htarget : target.val ≠ 0) :
    digit_count_loop0_loop0 num n target 0#i64 0#usize
      = ok (i64nat (cleanCountN num.val target (0:ℕ) (n:ℕ))
          (by have hle : cleanCountN num.val target (0:ℕ) (n:ℕ) ≤ num.val.length := by
                rw [cleanCountN_eq_numOcc num.val target htarget 0 (n:ℕ) (Nat.zero_le _)]
                unfold numOcc
                have h1 := List.countP_le_length
                  (p := fun x : Std.U8 => x.val = target.val)
                  (l := (num.val.drop 0).take ((n:ℕ) - 0))
                have h2 : ((num.val.drop 0).take ((n:ℕ) - 0)).length ≤ num.val.length := by
                  rw [List.length_take, List.length_drop]
                  omega
                omega
              omega)) := by
  have hz0 : ((0#i64 : Std.I64)).val = 0 := by rfl
  have hzeroZ : (0 : ℤ) ≤ ((0#i64 : Std.I64)).val := by rw [hz0]
  have hzero : (0 : ℕ) ≤ (((0#i64 : Std.I64)).val).toNat := by rw [hz0]; simp
  have hbound : ((0#i64 : Std.I64).val).toNat + cleanCountN num.val target (0:ℕ) (n:ℕ) ≤ 2^63 - 1 := by
    have hle : cleanCountN num.val target (0:ℕ) (n:ℕ) ≤ num.val.length := by
      rw [cleanCountN_eq_numOcc num.val target htarget 0 (n:ℕ) (Nat.zero_le _)]
      unfold numOcc
      have h1 := List.countP_le_length
        (p := fun x : Std.U8 => x.val = target.val)
        (l := (num.val.drop 0).take ((n:ℕ) - 0))
      have h2 : ((num.val.drop 0).take ((n:ℕ) - 0)).length ≤ num.val.length := by
        rw [List.length_take, List.length_drop]; omega
      omega
    have h2 : (2:ℕ) ≤ 2^63 - 1 := by norm_num
    omega
  have hkey := inner_char num n target hlen hlen_hi (n:ℕ) (0#i64) (0#usize)
    (by show (n:ℕ) - ((0#usize):ℕ) = (n:ℕ); rfl)
    (Nat.zero_le _)
    hzeroZ (by simp [hz0]) hbound hbound
  rw [hkey]
  congr 1
  apply Std.IScalar.val_eq_imp
  rw [i64nat_val, i64nat_val]
  have htn : ((0#i64 : Std.I64).val).toNat = 0 := by rw [hz0]; simp
  have hval0 : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
  rw [htn, hval0, Nat.zero_add]

theorem outer_char_true (num : Slice Std.U8) (n : Std.Usize) (hlen : (n:ℕ) ≤ num.val.length)
    (hn : (n:ℕ) = num.val.length)
    (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < (n:ℕ) →
      48 ≤ (num.val.getD i (⟨0, by norm_num⟩ : Std.U8)).val ∧
      (num.val.getD i (⟨0, by norm_num⟩ : Std.U8)).val ≤ 57) :
    ∀ (m : ℕ) (k : Std.Usize), (n:ℕ) - (k:ℕ) = m →
      digit_count_loop0 num n k = ok true →
      ∀ j, (k:ℕ) ≤ j → j < (n:ℕ) →
        countOfSpec num.val (48 + j) = (num.val.getD j (⟨0, by norm_num⟩ : Std.U8)).val - 48 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro k hmk hloop j hkj hjn
    rcases lt_or_ge (k:ℕ) (n:ℕ) with hkn | hkn
    · have hk : k < n := hkn
      have hklen : (k:ℕ) < num.val.length := lt_of_lt_of_le hk hlen
      have hk208 : (k:ℕ) < 208 := by omega
      have kbd : (k.val + 1) < 2 ^ UScalarTy.numBits UScalarTy.Usize := by
        have h1 : (k:ℕ) + 1 ≤ 11 := by omega
        have h2 : (11:ℕ) < 2^4 := by norm_num
        have h3 : 2^4 ≤ 2 ^ UScalarTy.numBits UScalarTy.Usize :=
          Nat.pow_le_pow_right (by norm_num) numBits_u8_ge_four
        omega
      have hjlen : (j:ℕ) < num.val.length := lt_of_lt_of_le hjn hlen
      have h48bv : ((48#u8 : Std.U8)).val = 48 := rfl
      have hcastval : ((UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) k : Std.U8)).val = (k:ℕ) := by
        rw [cast_u8_val]; omega
      rw [loop_step, outer_body_step num n k hk hklen hk208 kbd] at hloop
      have hadd : (48#u8 + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) k) : Result Std.U8)
          = ok (⟨48 + (k:ℕ), by
              have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
              rw [h]; omega⟩ : Std.U8) := by
        have hlt : (48#u8 : Std.U8).val + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) k).val < 256 := by
          rw [hcastval, h48bv]; omega
        rw [u8_add_val (48#u8) (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) k) hlt]
        apply congrArg
        apply UScalar.val_eq_imp_iff.mpr
        show (48#u8 : Std.U8).val + (UScalar.cast (src_ty := UScalarTy.Usize) (tgt_ty := UScalarTy.U8) k).val = 48 + (k:ℕ)
        rw [hcastval, h48bv]
      rw [hadd] at hloop
      simp only [bind_tc_ok] at hloop
      have htgt : ((⟨48 + (k:ℕ), by
          have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
          rw [h]; omega⟩ : Std.U8)).val ≠ 0 := by
        show 48 + (k:ℕ) ≠ 0; omega
      have hcount := inner_count_zero num n (⟨48 + (k:ℕ), by
          have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
          rw [h]; omega⟩ : Std.U8) hlen hlen_hi htgt
      rw [hcount] at hloop
      simp only [bind_tc_ok] at hloop
      have hk_n : (k:ℕ) < (n:ℕ) := hkn
      have hgetD := hdigits (k:ℕ) hk_n
      have hgetD48 : 48 ≤ (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val := hgetD.1
      have hsub : ((num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)) - (48#u8 : Std.U8) : Result Std.U8)
          = ok (⟨(num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48, by
            have hb : (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val < 256 := by
              have := (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).bv.isLt; simpa using this
            have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
            simp only [h]; omega⟩ : Std.U8) := by
        exact u8_sub_val _ hgetD48
      rw [hsub] at hloop
      simp only [bind_tc_ok] at hloop
      by_cases hcond : (i64nat (cleanCountN num.val (⟨48 + (k:ℕ), by
            have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
            rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ)) (by
            have hle : cleanCountN num.val (⟨48 + (k:ℕ), by
                have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
                rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ) ≤ num.val.length := by
              rw [cleanCountN_eq_numOcc _ _ htgt 0 (n:ℕ) (Nat.zero_le _)]
              unfold numOcc
              have h1 := List.countP_le_length
                (p := fun x : Std.U8 => x.val = (⟨48 + (k:ℕ), by
                    have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
                    rw [h]; omega⟩ : Std.U8).val)
                (l := (num.val.drop 0).take ((n:ℕ) - 0))
              have h2 : ((num.val.drop 0).take ((n:ℕ) - 0)).length ≤ num.val.length := by
                rw [List.length_take, List.length_drop]; omega
              omega
            have h2 : (2:ℕ) ≤ 2^63 - 1 := by norm_num
            omega) !=
            UScalar.hcast IScalarTy.I64
              (⟨(num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48, by
            have hb : (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val < 256 := by
              have := (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).bv.isLt; simpa using this
            have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
            simp only [h]; omega⟩ : Std.U8)) = true
      · exfalso
        rw [if_pos hcond] at hloop
        rw [show (pure (ControlFlow.done false) : Result (ControlFlow Std.Usize Bool))
              = ok (ControlFlow.done false) from rfl] at hloop
        have hred : (ok false : Result Bool)
            = (do let r ← (ok (ControlFlow.done false) : Result (ControlFlow Std.Usize Bool));
                  match r with
                    | ControlFlow.cont i1 => digit_count_loop0 num n i1
                    | ControlFlow.done b => ok b) :=
          (bind_tc_ok (ControlFlow.done false)
            (fun r => match r with
              | ControlFlow.cont i1 => digit_count_loop0 num n i1
              | ControlFlow.done b => ok b)).symm
        rw [← hred] at hloop
        exact absurd (ret_inj_bool hloop) (by decide)
      · rw [if_neg hcond] at hloop
        rw [show (pure (ControlFlow.cont (⟨(k:ℕ)+1, kbd⟩ : Std.Usize))
              : Result (ControlFlow Std.Usize Bool))
              = ok (ControlFlow.cont (⟨(k:ℕ)+1, kbd⟩ : Std.Usize)) from rfl] at hloop
        have hred : digit_count_loop0 num n (⟨(k:ℕ)+1, kbd⟩ : Std.Usize)
            = (do let r ← (ok (ControlFlow.cont (⟨(k:ℕ)+1, kbd⟩ : Std.Usize)) :
                  Result (ControlFlow Std.Usize Bool));
                  match r with
                    | ControlFlow.cont i1 => digit_count_loop0 num n i1
                    | ControlFlow.done b => ok b) :=
          (bind_tc_ok (ControlFlow.cont (⟨(k:ℕ)+1, kbd⟩ : Std.Usize))
            (fun r => match r with
              | ControlFlow.cont i1 => digit_count_loop0 num n i1
              | ControlFlow.done b => ok b)).symm
        rw [← hred] at hloop
        have hloop1 : digit_count_loop0 num n (⟨(k:ℕ)+1, kbd⟩ : Std.Usize) = ok true := hloop
        set cc : Std.I64 := i64nat (cleanCountN num.val (⟨48 + (k:ℕ), by
              have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
              rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ)) (by
              have hle : cleanCountN num.val (⟨48 + (k:ℕ), by
                  have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
                  rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ) ≤ num.val.length := by
                rw [cleanCountN_eq_numOcc _ _ htgt 0 (n:ℕ) (Nat.zero_le _)]
                unfold numOcc
                have h1 := List.countP_le_length
                  (p := fun x : Std.U8 => x.val = (⟨48 + (k:ℕ), by
                      have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
                      rw [h]; omega⟩ : Std.U8).val)
                  (l := (num.val.drop 0).take ((n:ℕ) - 0))
                have h2 : ((num.val.drop 0).take ((n:ℕ) - 0)).length ≤ num.val.length := by
                  rw [List.length_take, List.length_drop]; omega
                omega
              have h2 : (2:ℕ) ≤ 2^63 - 1 := by norm_num
              omega) with hcc_def
        set exp : Std.I64 := UScalar.hcast IScalarTy.I64
              (⟨(num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48, by
            have hb : (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val < 256 := by
              have := (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).bv.isLt; simpa using this
            have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
            simp only [h]; omega⟩ : Std.U8) with hexp_def
        have heq : cc = exp := by
          by_contra hne
          apply hcond
          simp only [bne_iff_ne]
          exact hne
        rw [hcc_def, hexp_def] at heq
        have hcount_eq := congrArg (fun x : Std.I64 => x.val) heq
        rw [i64nat_val] at hcount_eq
        rw [hcast_i64_val] at hcount_eq
        have hccz : (cleanCountN num.val (⟨48 + (k:ℕ), by
              have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
              rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ) : ℤ)
            = ((num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48 : ℤ) := by
          exact_mod_cast hcount_eq
        have hcc : cleanCountN num.val (⟨48 + (k:ℕ), by
            have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
            rw [h]; omega⟩ : Std.U8) (0:ℕ) (n:ℕ) = (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48 := by
          exact_mod_cast hccz
        have hccspec : countOfSpec num.val (48 + (k:ℕ)) = (num.val.getD (k:ℕ) (⟨0, by norm_num⟩ : Std.U8)).val - 48 := by
          have hz := cleanCountN_zero_eq_countOf num.val (⟨48 + (k:ℕ), by
              have h : UScalarTy.numBits UScalarTy.U8 = 8 := rfl
              rw [h]; omega⟩ : Std.U8) htgt
          rw [hn] at hcc
          rw [← hcc, hz]
          rfl
        rcases Nat.lt_or_ge (k:ℕ) j with hkj_lt | hkj_ge
        · have hk_n : (k:ℕ) < (n:ℕ) := hkn
          have hval : ((⟨(k:ℕ)+1, kbd⟩ : Std.Usize) : ℕ) = (k:ℕ) + 1 := rfl
          have hlt : (n:ℕ) - ((⟨(k:ℕ)+1, kbd⟩ : Std.Usize) : ℕ) < m := by
            rw [hval, ← hmk]; omega
          exact IH ((n:ℕ) - ((⟨(k:ℕ)+1, kbd⟩ : Std.Usize) : ℕ)) hlt
            (⟨(k:ℕ)+1, kbd⟩ : Std.Usize) rfl hloop1 j (by omega) hjn
        · have hjeq : j = (k:ℕ) := by omega
          subst hjeq
          exact hccspec
    · omega

theorem spec_7 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → (occursIn num.val (48 + i) ↔ byteAt num.val i ≠ 48) := by
  intro r hcount hr i hi
  -- set n := Slice.len num
  set n : Std.Usize := Slice.len num with hn_def
  have hn_len : (n : ℕ) = num.val.length := by
    simp [hn_def, Slice.len]
  have hlen : (n : ℕ) ≤ num.val.length := le_of_eq hn_len
  -- digit_count num = digit_count_loop0 num n 0#usize
  have hdc : digit_count num = digit_count_loop0 num n 0#usize := rfl
  -- hdigits in getD form
  have hdigits' : ∀ j, j < (n:ℕ) →
      48 ≤ (num.val.getD j (⟨0, by norm_num⟩ : Std.U8)).val ∧
      (num.val.getD j (⟨0, by norm_num⟩ : Std.U8)).val ≤ 57 := by
    intro j hj
    have h := hdigits j (by omega)
    exact h
  -- apply outer_char_true at k = 0#usize, m = n, j = i
  have hloop0 : digit_count_loop0 num n (0#usize) = ok true := by
    rw [← hdc, hcount, hr]
  have hm : (n:ℕ) - ((0#usize : Std.Usize):ℕ) = (n:ℕ) := by
    show (n:ℕ) - 0 = (n:ℕ); rfl
  have hkey := outer_char_true num n hlen hn_len hlen_hi hdigits' (n:ℕ) (0#usize) hm hloop0 i
    (by show ((0#usize : Std.Usize):ℕ) ≤ i; exact Nat.zero_le i) hi
  -- hkey : countOfSpec num.val (48 + i) = byteAt num.val i - 48
  have hdef : ((⟨0, by norm_num⟩ : Std.U8)) = (0#u8 : Std.U8) := rfl
  have hkey' : countOfSpec num.val (48 + i) = byteAt num.val i - 48 := by
    rw [byteAt, ← hdef]
    exact hkey
  -- bridge occursIn ↔ countOfSpec > 0
  have hbridge : occursIn num.val (48 + i) ↔ 0 < countOfSpec num.val (48 + i) := by
    unfold occursIn countOfSpec
    constructor
    · rintro ⟨x, hx, hxv⟩
      apply List.length_pos_of_mem
      rw [List.mem_filter]
      refine ⟨hx, ?_⟩
      simp [hxv]
    · intro hpos
      rw [List.length_pos_iff] at hpos
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hpos
      rw [List.mem_filter] at hy
      refine ⟨y, hy.1, ?_⟩
      simpa using hy.2
  -- byteAt i - 48 > 0 ↔ byteAt i ≠ 48
  have hb48 := hdigits i hi
  obtain ⟨hb_lo, hb_hi⟩ := hb48
  rw [hbridge, hkey']
  show 0 < byteAt num.val i - 48 ↔ byteAt num.val i ≠ 48
  omega

theorem spec_7_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∀ r : Bool, digit_count num = ok r → r = true →
      ∀ i, i < num.val.length → (occursIn num.val (48 + i) ↔ byteAt num.val i ≠ 48)) := by
  sorry

/-- The function returns a result r with r = true.
  Preconditions: num is the five-byte slice [50, 49, 50, 48, 48] (the ASCII codes of "21200"). -/
theorem spec_8 (num : Slice Std.U8)
    (hnum : num.val = [50#u8, 49#u8, 50#u8, 48#u8, 48#u8]) :
    ∃ r : Bool, digit_count num = ok r ∧ r = true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hnum : num.val = [50#u8, 49#u8, 50#u8, 48#u8, 48#u8]), ∃ r : Bool, digit_count num = ok r ∧ r = true) := by
  sorry

/-- The function returns a result r, and r = true if and only if the byte sequence num is exactly [54, 50, 49, 48, 48, 48, 49, 48, 48, 48] (the ASCII codes of "6210001000").
  Preconditions: Let n = len(num). Assume 1 <= n <= 10, n = 10, and for every i with 0 <= i < n, 48 <= num[i] <= 57. -/
theorem spec_9 (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57) :
    ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [54#u8, 50#u8, 49#u8, 48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8]) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (num : Slice Std.U8)
    (hlen_lo : 1 ≤ num.val.length) (hlen_hi : num.val.length ≤ 10)
    (hlen : num.val.length = 10)
    (hdigits : ∀ i, i < num.val.length → 48 ≤ byteAt num.val i ∧ byteAt num.val i ≤ 57), ∃ r : Bool, digit_count num = ok r ∧
      (r = true ↔
        num.val = [54#u8, 50#u8, 49#u8, 48#u8, 48#u8, 48#u8, 49#u8, 48#u8, 48#u8, 48#u8])) := by
  sorry

end AegisSpec.DigitCount
