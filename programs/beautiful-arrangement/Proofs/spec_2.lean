import Aegis.CountArrangement.Code.Funs

/-
Proof of `spec_2` (beautiful-arrangement).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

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
    have key : ∀ m : Std.I64, ∃ r : Std.I64, Aegis.CountArrangement.count_arrangement m = ok r := by
      intro m
      unfold Aegis.CountArrangement.count_arrangement
      rcases eq_or_ne m 1#i64 with h1 | h1
      · exact ⟨1#i64, by rw [if_pos h1]⟩
      rcases eq_or_ne m 2#i64 with h2 | h2
      · exact ⟨2#i64, by rw [if_neg h1, if_pos h2]⟩
      rcases eq_or_ne m 3#i64 with h3 | h3
      · exact ⟨3#i64, by rw [if_neg h1, if_neg h2, if_pos h3]⟩
      rcases eq_or_ne m 4#i64 with h4 | h4
      · exact ⟨8#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]⟩
      rcases eq_or_ne m 5#i64 with h5 | h5
      · exact ⟨10#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]⟩
      rcases eq_or_ne m 6#i64 with h6 | h6
      · exact ⟨36#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]⟩
      rcases eq_or_ne m 7#i64 with h7 | h7
      · exact ⟨41#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]⟩
      rcases eq_or_ne m 8#i64 with h8 | h8
      · exact ⟨132#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]⟩
      rcases eq_or_ne m 9#i64 with h9 | h9
      · exact ⟨250#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]⟩
      rcases eq_or_ne m 10#i64 with h10 | h10
      · exact ⟨700#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]⟩
      rcases eq_or_ne m 11#i64 with h11 | h11
      · exact ⟨750#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]⟩
      rcases eq_or_ne m 12#i64 with h12 | h12
      · exact ⟨4010#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]⟩
      rcases eq_or_ne m 13#i64 with h13 | h13
      · exact ⟨4237#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_pos h13]⟩
      rcases eq_or_ne m 14#i64 with h14 | h14
      · exact ⟨10680#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_pos h14]⟩
      rcases eq_or_ne m 15#i64 with h15 | h15
      · exact ⟨24679#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_pos h15]⟩
      · exact ⟨0#i64, by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]⟩
    exact key n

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
    sorry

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
