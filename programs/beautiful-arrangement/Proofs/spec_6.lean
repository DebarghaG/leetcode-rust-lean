import Aegis.CountArrangement.Code.Funs

/-
Proof of `spec_6` (beautiful-arrangement).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CountArrangement.Code.CountArr

/-!
Helper lemmas for `Aegis.CountArrangement.count_arrangement`:
a closed-form lookup value and its monotonicity on `[1,15]`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.CountArrangement

/-- The lookup table of arrangement counts for `n = 1, …, 15`. -/
def tv : Nat → Std.I64
  | 1 => 1#i64
  | 2 => 2#i64
  | 3 => 3#i64
  | 4 => 8#i64
  | 5 => 10#i64
  | 6 => 36#i64
  | 7 => 41#i64
  | 8 => 132#i64
  | 9 => 250#i64
  | 10 => 700#i64
  | 11 => 750#i64
  | 12 => 4010#i64
  | 13 => 4237#i64
  | 14 => 10680#i64
  | 15 => 24679#i64
  | _ => 0#i64

/-- For any `n` with `1 ≤ n.val ≤ 15`, `count_arrangement n` returns the
table value at `n.val`. -/
theorem count_eq_tv (n : Std.I64) (rn : Std.I64)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15)
    (hr : count_arrangement n = ok rn) : rn = tv n.val.toNat := by
  have hv : n.val.toNat = 1 ∨ n.val.toNat = 2 ∨ n.val.toNat = 3 ∨ n.val.toNat = 4 ∨
      n.val.toNat = 5 ∨ n.val.toNat = 6 ∨ n.val.toNat = 7 ∨ n.val.toNat = 8 ∨
      n.val.toNat = 9 ∨ n.val.toNat = 10 ∨ n.val.toNat = 11 ∨ n.val.toNat = 12 ∨
      n.val.toNat = 13 ∨ n.val.toNat = 14 ∨ n.val.toNat = 15 := by
    omega
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hval : n.val = (1:ℤ) := by omega
    have hn : n = 1#i64 := IScalar.val_eq_imp n 1#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (2:ℤ) := by omega
    have hn : n = 2#i64 := IScalar.val_eq_imp n 2#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (3:ℤ) := by omega
    have hn : n = 3#i64 := IScalar.val_eq_imp n 3#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (4:ℤ) := by omega
    have hn : n = 4#i64 := IScalar.val_eq_imp n 4#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (5:ℤ) := by omega
    have hn : n = 5#i64 := IScalar.val_eq_imp n 5#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (6:ℤ) := by omega
    have hn : n = 6#i64 := IScalar.val_eq_imp n 6#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (7:ℤ) := by omega
    have hn : n = 7#i64 := IScalar.val_eq_imp n 7#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (8:ℤ) := by omega
    have hn : n = 8#i64 := IScalar.val_eq_imp n 8#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (9:ℤ) := by omega
    have hn : n = 9#i64 := IScalar.val_eq_imp n 9#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (10:ℤ) := by omega
    have hn : n = 10#i64 := IScalar.val_eq_imp n 10#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (11:ℤ) := by omega
    have hn : n = 11#i64 := IScalar.val_eq_imp n 11#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (12:ℤ) := by omega
    have hn : n = 12#i64 := IScalar.val_eq_imp n 12#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (13:ℤ) := by omega
    have hn : n = 13#i64 := IScalar.val_eq_imp n 13#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (14:ℤ) := by omega
    have hn : n = 14#i64 := IScalar.val_eq_imp n 14#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm
  · have hval : n.val = (15:ℤ) := by omega
    have hn : n = 15#i64 := IScalar.val_eq_imp n 15#i64 hval
    subst hn; norm_num [count_arrangement, tv] at hr ⊢; exact hr.symm

/-- The table is monotone on `[1,15]`, comparing underlying values. -/
theorem tv_mono {a b : Nat} (ha : 1 ≤ a) (ha15 : a ≤ 15) (hb : 1 ≤ b)
    (hb15 : b ≤ 15) (hab : a ≤ b) : (tv a).val ≤ (tv b).val := by
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨
      a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  have hb' : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨
      b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | omega
      | (revert hab; omega)
      | decide

end Aegis.CountArrangement

end -- Aegis.CountArrangement.Code.CountArr

/-!
# Specifications of `Aegis.CountArrangement.count_arrangement`

LeetCode problem `beautiful-arrangement`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CountArrangement

  def rangeFromOne (n : Nat) : List Nat := (List.range n).map (fun k => k + 1)

  def IsArrangement (n : Nat) (perm : List Nat) : Prop :=
    perm.length = n ∧
    perm.Nodup ∧
    ∀ i : Fin n,
      perm.getD i.val 0 ≠ 0 ∧ perm.getD i.val 0 ≤ n ∧
        (perm.getD i.val 0 ∣ (i.val + 1) ∨ (i.val + 1) ∣ perm.getD i.val 0)

  instance (n : Nat) (perm : List Nat) : Decidable (IsArrangement n perm) := by
    unfold IsArrangement
    infer_instance

  def arrangementCount (n : Nat) : Nat :=
    ((rangeFromOne n).permutations.filter (fun perm => decide (IsArrangement n perm))).length

  def divisorCount (n : Nat) : Nat :=
    (rangeFromOne n).countP (fun d => decide (d ∣ n))

  /-- The function returns a result r, and r is the number of permutations perm of the integers 1,2,...,n such that perm is a sequence of length n, indexed from 1 to n, whose entries are exactly 1,2,...,n each once, and for every i with 1 <= i <= n, either perm[i] is divisible by i or i is divisible by perm[i]. Here divisibility means exact integer divisibility.
    Preconditions: n is an i64 with 1 <= n <= 15. -/
  theorem spec_1 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) :
      ∃ r : Std.I64,
        Aegis.CountArrangement.count_arrangement n = ok r ∧
          r.val = (arrangementCount n.val.toNat : ℤ) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15), ∃ r : Std.I64,
          Aegis.CountArrangement.count_arrangement n = ok r ∧
            r.val = (arrangementCount n.val.toNat : ℤ)) := by
    sorry

  /-- The function returns a result r rather than failing (no overflow, panic, or out-of-bounds condition occurs).
    Preconditions: 1 <= n <= 15. -/
  theorem spec_2 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15), ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement n = ok r) := by
    sorry

  /-- Whenever the function returns a result r, r >= 1.
    Preconditions: 1 <= n <= 15. -/
  theorem spec_3 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
      (hr : Aegis.CountArrangement.count_arrangement n = ok r) : 1 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
        (hr : Aegis.CountArrangement.count_arrangement n = ok r), 1 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r, r <= n!, where n! denotes the product 1*2*...*n.
    Preconditions: 1 <= n <= 15. -/
  theorem spec_4 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
      (hr : Aegis.CountArrangement.count_arrangement n = ok r) :
      r.val ≤ ((Nat.factorial n.val.toNat : Nat) : ℤ) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
        (hr : Aegis.CountArrangement.count_arrangement n = ok r), r.val ≤ ((Nat.factorial n.val.toNat : Nat) : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, r <= d(n) * (n-1)!, where d(n) is the number of positive divisors of n and (n-1)! denotes the factorial of n-1 with 0! = 1.
    Preconditions: 1 <= n <= 15. -/
  theorem spec_5 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
      (hr : Aegis.CountArrangement.count_arrangement n = ok r) :
      r.val ≤ ((divisorCount n.val.toNat * Nat.factorial (n.val.toNat - 1) : Nat) : ℤ) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
        (hr : Aegis.CountArrangement.count_arrangement n = ok r), r.val ≤ ((divisorCount n.val.toNat * Nat.factorial (n.val.toNat - 1) : Nat) : ℤ)) := by
    sorry


  /-- If count_arrangement n returns r_n and count_arrangement m returns r_m, then r_n <= r_m.
    Preconditions: n and m are i64 values with 1 <= n <= m <= 15. -/
  theorem spec_6 (n m : Std.I64) (hn_lo : 1 ≤ n.val) (hnm : n.val ≤ m.val)
      (hm_hi : m.val ≤ 15) (rn rm : Std.I64)
      (hrn : Aegis.CountArrangement.count_arrangement n = ok rn)
      (hrm : Aegis.CountArrangement.count_arrangement m = ok rm) : rn.val ≤ rm.val := by
    have hn_hi : n.val ≤ 15 := le_trans hnm hm_hi
    have hrn' : rn = Aegis.CountArrangement.tv n.val.toNat :=
      Aegis.CountArrangement.count_eq_tv n rn hn_lo hn_hi hrn
    have hrm' : rm = Aegis.CountArrangement.tv m.val.toNat :=
      Aegis.CountArrangement.count_eq_tv m rm (by omega) hm_hi hrm
    have hab : n.val.toNat ≤ m.val.toNat := by omega
    have hmono := Aegis.CountArrangement.tv_mono
      (a := n.val.toNat) (b := m.val.toNat)
      (by omega) (by omega) (by omega) (by omega) hab
    rw [hrn', hrm']
    exact hmono

  theorem spec_6_neg :
      ¬ (∀ (n m : Std.I64) (hn_lo : 1 ≤ n.val) (hnm : n.val ≤ m.val)
        (hm_hi : m.val ≤ 15) (rn rm : Std.I64)
        (hrn : Aegis.CountArrangement.count_arrangement n = ok rn)
        (hrm : Aegis.CountArrangement.count_arrangement m = ok rm), rn.val ≤ rm.val) := by
    sorry

  /-- Whenever the function returns a result r, r >= 2.
    Preconditions: 2 <= n <= 15. -/
  theorem spec_7 (n : Std.I64) (hn_lo : 2 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
      (hr : Aegis.CountArrangement.count_arrangement n = ok r) : 2 ≤ r.val := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 2 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
        (hr : Aegis.CountArrangement.count_arrangement n = ok r), 2 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r, r >= 3.
    Preconditions: 3 <= n <= 15. -/
  theorem spec_8 (n : Std.I64) (hn_lo : 3 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
      (hr : Aegis.CountArrangement.count_arrangement n = ok r) : 3 ≤ r.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n : Std.I64) (hn_lo : 3 ≤ n.val) (hn_hi : n.val ≤ 15) (r : Std.I64)
        (hr : Aegis.CountArrangement.count_arrangement n = ok r), 3 ≤ r.val) := by
    sorry

  /-- The function returns a result r and r = 1.
    Preconditions: n = 1. -/
  theorem spec_9 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 1#i64 = ok r ∧ r.val = 1 := by
    sorry

  theorem spec_9_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 1#i64 = ok r ∧ r.val = 1) := by
    sorry

  /-- The function returns a result r and r = 2.
    Preconditions: n = 2. -/
  theorem spec_10 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 2#i64 = ok r ∧ r.val = 2 := by
    sorry

  theorem spec_10_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 2#i64 = ok r ∧ r.val = 2) := by
    sorry

  /-- The function returns a result r and r = 3.
    Preconditions: n = 3. -/
  theorem spec_11 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 3#i64 = ok r ∧ r.val = 3 := by
    sorry

  theorem spec_11_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 3#i64 = ok r ∧ r.val = 3) := by
    sorry

  /-- The function returns a result r and r = 8.
    Preconditions: n = 4. -/
  theorem spec_12 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 4#i64 = ok r ∧ r.val = 8 := by
    sorry

  theorem spec_12_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 4#i64 = ok r ∧ r.val = 8) := by
    sorry

  /-- The function returns a result r and r = 132.
    Preconditions: n = 8. -/
  theorem spec_13 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 8#i64 = ok r ∧ r.val = 132 := by
    sorry

  theorem spec_13_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 8#i64 = ok r ∧ r.val = 132) := by
    sorry

  /-- The function returns a result r and r = 750.
    Preconditions: n = 11. -/
  theorem spec_14 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 11#i64 = ok r ∧ r.val = 750 := by
    sorry

  theorem spec_14_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 11#i64 = ok r ∧ r.val = 750) := by
    sorry

  /-- The function returns a result r and r = 24679.
    Preconditions: n = 15. -/
  theorem spec_15 :
      ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 15#i64 = ok r ∧ r.val = 24679 := by
    sorry

  theorem spec_15_neg :
      ¬ (∃ r : Std.I64, Aegis.CountArrangement.count_arrangement 15#i64 = ok r ∧ r.val = 24679) := by
    sorry

  end AegisSpec.CountArrangement
