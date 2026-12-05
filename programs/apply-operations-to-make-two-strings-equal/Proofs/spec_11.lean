import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_11` (apply-operations-to-make-two-strings-equal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-two-strings-equal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MinOperations

def isBitByte (b : Std.U8) : Prop := b.val = 48 ∨ b.val = 49

def AllBits (s : Slice Std.U8) : Prop := ∀ i b, s.get? i = some b → isBitByte b

def mismatchSet (s1 s2 : Slice Std.U8) : Finset ℕ :=
  (Finset.range s1.length).filter fun i => s1.get? i ≠ s2.get? i

def mismatchCount (s1 s2 : Slice Std.U8) : ℕ := (mismatchSet s1 s2).card

def IsPerfectMatching (M : Finset ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 < p.2 ∧ p.1 ∈ M ∧ p.2 ∈ M) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ i ∈ M, ∃ p ∈ P, p.1 = i ∨ p.2 = i)

def matchingCost (x : ℤ) (P : Finset (ℕ × ℕ)) : ℤ :=
  Finset.sum P fun p => min x ((p.2 : ℤ) - (p.1 : ℤ))

noncomputable def perfectMatchings (M : Finset ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (M.product M).powerset.filter (fun P => IsPerfectMatching M P)

noncomputable def minMatchingCost (M : Finset ℕ) (x : ℤ) : ℤ :=
  if h : (perfectMatchings M).Nonempty then
    ((perfectMatchings M).image (matchingCost x)).min' (h.image (matchingCost x))
  else 0

noncomputable def increasingElems (M : Finset ℕ) : List ℕ := M.toList.insertionSort (· ≤ ·)

def consecutivePairSum : List ℕ → ℤ
  | a :: b :: rest => ((b : ℤ) - (a : ℤ)) + consecutivePairSum rest
  | _ => 0

def consecutivePairMinSum (x : ℤ) : List ℕ → ℤ
  | a :: b :: rest => min x ((b : ℤ) - (a : ℤ)) + consecutivePairMinSum x rest
  | _ => 0

inductive Op where

  | flipTwo (i j : ℕ)

  | flipAdj (i : ℕ)

def Op.cost (x : ℤ) : Op → ℤ
  | .flipTwo _ _ => x
  | .flipAdj _ => 1

def Op.Allowed (n : ℕ) : Op → Prop
  | .flipTwo i j => i < n ∧ j < n ∧ i ≠ j
  | .flipAdj i => i + 1 < n

def flipVal (v : ℕ) : ℕ := if v = 48 then 49 else if v = 49 then 48 else v

def flipPos (l : List ℕ) (i : ℕ) : List ℕ := l.set i (flipVal (l.getD i 0))

def Op.apply : Op → List ℕ → List ℕ
  | .flipTwo i j, l => flipPos (flipPos l i) j
  | .flipAdj i, l => flipPos (flipPos l i) (i + 1)

def runOps (ops : List Op) (l : List ℕ) : List ℕ := ops.foldl (fun l op => op.apply l) l

def opsCost (x : ℤ) (ops : List Op) : ℤ := (ops.map (Op.cost x)).sum

def byteVals (s : Slice Std.U8) : List ℕ := s.val.map fun b => b.val

def Transforms (s1 s2 : Slice Std.U8) (ops : List Op) : Prop :=
  (∀ op ∈ ops, op.Allowed s1.length) ∧ runOps ops (byteVals s1) = byteVals s2

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. Whenever min_operations(s1, s2, x) returns a result r, the following holds: if k is odd then r = -1; if k is even then r is the minimum, over all perfect matchings P of M, of the sum over unordered pairs {i,j} in P of min(x, |i-j|). A perfect matching of M is a partition of M into unordered pairs; the empty set has the unique empty perfect matching, whose sum is 0. Here |i-j| is the absolute difference of the indices.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_1 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (Odd (mismatchCount s1 s2) → r.val = -1) ∧
        (Even (mismatchCount s1 s2) →
          r.val = minMatchingCost (mismatchSet s1 s2) x.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (Odd (mismatchCount s1 s2) → r.val = -1) ∧
        (Even (mismatchCount s1 s2) →
          r.val = minMatchingCost (mismatchSet s1 s2) x.val)) := by
  sorry

/-- For every input satisfying the preconditions, the call min_operations(s1, s2, x) returns a result r; it does not fail (in particular, it does not overflow, access out of bounds, or panic).
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_2 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∃ r, Aegis.MinOperations.min_operations s1 s2 x = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∃ r, Aegis.MinOperations.min_operations s1 s2 x = ok r) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. If k is odd, then whenever min_operations(s1, s2, x) returns a result r, r = -1.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_3 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Odd (mismatchCount s1 s2)) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val = -1 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Odd (mismatchCount s1 s2)), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val = -1) := by
  sorry

/-- If s1[i] = s2[i] for every i with 0 <= i < n, then whenever min_operations(s1, s2, x) returns a result r, r = 0.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_4 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (heq : ∀ i, i < s1.length → s1.get? i = s2.get? i) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (heq : ∀ i, i < s1.length → s1.get? i = s2.get? i), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val = 0) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] }. If M = {i, j} with 0 <= i < j < n, then whenever min_operations(s1, s2, x) returns a result r, r = min(x, j - i).
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_5 (s1 s2 : Slice Std.U8) (x : Std.I64) (i j : ℕ)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hij : i < j) (hj : j < s1.length)
    (hM : mismatchSet s1 s2 = {i, j}) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = min x.val ((j : ℤ) - (i : ℤ)) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64) (i j : ℕ)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hij : i < j) (hj : j < s1.length)
    (hM : mismatchSet s1 s2 = {i, j}), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = min x.val ((j : ℤ) - (i : ℤ))) := by
  sorry

/-- Let n = len(s1). If n is even and s1[i] != s2[i] for every i with 0 <= i < n, then whenever min_operations(s1, s2, x) returns a result r, r = n/2.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_6 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hn : Even s1.length)
    (hdiff : ∀ i, i < s1.length → s1.get? i ≠ s2.get? i) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = ((s1.length / 2 : ℕ) : ℤ) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hn : Even s1.length)
    (hdiff : ∀ i, i < s1.length → s1.get? i ≠ s2.get? i), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = ((s1.length / 2 : ℕ) : ℤ)) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. If x = 1, then whenever min_operations(s1, s2, x) returns a result r, r = k/2 if k is even and r = -1 if k is odd.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_7 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hx : x.val = 1) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (Even (mismatchCount s1 s2) → r.val = ((mismatchCount s1 s2 / 2 : ℕ) : ℤ)) ∧
        (Odd (mismatchCount s1 s2) → r.val = -1) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hx : x.val = 1), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (Even (mismatchCount s1 s2) → r.val = ((mismatchCount s1 s2 / 2 : ℕ) : ℤ)) ∧
        (Odd (mismatchCount s1 s2) → r.val = -1)) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. If k is even, then whenever min_operations(s1, s2, x) returns a result r, k/2 <= r <= (k/2) * x.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_8 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      ((mismatchCount s1 s2 / 2 : ℕ) : ℤ) ≤ r.val ∧
        r.val ≤ ((mismatchCount s1 s2 / 2 : ℕ) : ℤ) * x.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      ((mismatchCount s1 s2 / 2 : ℕ) : ℤ) ≤ r.val ∧
        r.val ≤ ((mismatchCount s1 s2 / 2 : ℕ) : ℤ) * x.val) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. If k is even and the elements of M in increasing order are a_0 < a_1 < ... < a_{k-1} (with k=0 giving the empty sum 0), then whenever min_operations(s1, s2, x) returns a result r, r <= sum_{t=0,2,4,...,k-2} (a_{t+1} - a_t).
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_9 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val ≤ consecutivePairSum (increasingElems (mismatchSet s1 s2)) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val ≤ consecutivePairSum (increasingElems (mismatchSet s1 s2))) := by
  sorry

/-- Whenever min_operations(s1, s2, x1) returns a result r1 and min_operations(s1, s2, x2) returns a result r2, r1 <= r2.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500; 1 <= x1 <= x2 <= 500; and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_10 (s1 s2 : Slice Std.U8) (x1 x2 : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x1.val) (hx12 : x1.val ≤ x2.val) (hx2 : x2.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r1 r2, Aegis.MinOperations.min_operations s1 s2 x1 = ok r1 →
      Aegis.MinOperations.min_operations s1 s2 x2 = ok r2 → r1.val ≤ r2.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x1 x2 : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x1.val) (hx12 : x1.val ≤ x2.val) (hx2 : x2.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r1 r2, Aegis.MinOperations.min_operations s1 s2 x1 = ok r1 →
      Aegis.MinOperations.min_operations s1 s2 x2 = ok r2 → r1.val ≤ r2.val) := by
  sorry

namespace MinOpsCongrAux

open Aeneas Aeneas.Std Result Aegis.MinOperations

/-- In bounds: `index_usize` returns `ok v` and `get?` returns `some v` for some value `v`. -/
theorem index_usize_in_bounds {s : Slice Std.U8} (i : Std.Usize) (h : (i:ℕ) < s.length) :
    ∃ v, s.index_usize i = ok v ∧ s.get? (i:ℕ) = some v := by
  have hbU : s[i]? = some ((↑s)[(i:ℕ)]) := by
    rw [Slice.getElem?_Usize_eq]
    exact List.getElem?_eq_getElem (by exact h)
  have hbN : s[(i:ℕ)]? = some ((↑s)[(i:ℕ)]) :=
    List.getElem?_eq_getElem (by exact h)
  refine ⟨((↑s)[(i:ℕ)]), ?_, ?_⟩
  · unfold Slice.index_usize
    rw [hbU]
  · show s.get? (i:ℕ) = some ((↑s)[(i:ℕ)])
    rw [show s.get? (i:ℕ) = s[(i:ℕ)]? from rfl, hbN]

/-- One unfolding step of loop0. -/
theorem loop0_step (s1 s2 : Slice Std.U8) (n : Std.Usize) (pos : alloc.vec.Vec Std.I64)
    (i : Std.Usize) :
    min_operations_loop0 s1 s2 n pos i =
      (do let r ← min_operations_loop0.body s1 s2 n pos i
          match r with
          | ControlFlow.cont x =>
              Aeneas.Std.loop
                (fun x => min_operations_loop0.body s1 s2 n x.1 x.2) x
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [min_operations_loop0, Aeneas.Std.loop]
  dsimp only [min_operations_loop0]
  congr 1
  funext r
  cases r <;> rfl

/-- In-bounds comparison equivalence: the `index_usize` mismatch of a pair equals the
    `get?` mismatch. -/
theorem index_usize_ne_iff {s1 s2 : Slice Std.U8} (lo : Std.Usize)
    (h1 : (lo:ℕ) < s1.length) (h2 : (lo:ℕ) < s2.length) :
    (s1.index_usize lo ≠ s2.index_usize lo) ↔ (s1.get? (lo:ℕ) ≠ s2.get? (lo:ℕ)) := by
  obtain ⟨v1, hi1, hg1⟩ := index_usize_in_bounds (s := s1) lo h1
  obtain ⟨v2, hi2, hg2⟩ := index_usize_in_bounds (s := s2) lo h2
  rw [hi1, hi2, hg1, hg2]
  simp only [ne_eq, Result.ok.injEq, Option.some.injEq]

/-- The mismatch predicate agreement, restricted to indices `≥ lo`, up to length `n`. -/
def Agrees (s1 s2 t1 t2 : Slice Std.U8) (n : ℕ) (lo : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < n → (s1.get? j ≠ s2.get? j ↔ t1.get? j ≠ t2.get? j)

/-- For small indices, `lo + 1#usize` evaluates to `ok next` for some `next`. -/
theorem exists_add_one (lo : Std.Usize) (hlt : (lo:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ next : Std.Usize, (lo + 1#usize : Result (UScalar UScalarTy.Usize)) = ok next ∧
      (next : ℕ) = (lo:ℕ) + 1 := by
  refine ⟨UScalar.ofNatCore ((lo:ℕ) + 1) ?_, ?_, rfl⟩
  · exact hlt
  · have hone : ((1#usize : Std.Usize):ℕ) = 1 := by decide
    show UScalar.add lo (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    unfold UScalar.check_bounds
    have hb : decide ((lo:ℕ) + ((1#usize : Std.Usize):ℕ) < 2 ^ UScalarTy.Usize.numBits) = true := by
      rw [hone]; exact decide_eq_true_eq.mpr hlt
    rw [dif_pos hb]
    rfl

/-- The loop bodies of `(s1,s2)` and `(t1,t2)` agree at every index, provided the
    mismatch predicates agree from index `0` up to `n`. -/
theorem body_congr (s1 s2 t1 t2 : Slice Std.U8) (n : Std.Usize)
    (hlen1 : s1.length = (n:ℕ)) (hlen2 : s2.length = (n:ℕ))
    (hlen3 : t1.length = (n:ℕ)) (hlen4 : t2.length = (n:ℕ))
    (hagree : Agrees s1 s2 t1 t2 (n:ℕ) 0) :
    ∀ (pos : alloc.vec.Vec Std.I64) (lo : Std.Usize),
      min_operations_loop0.body s1 s2 n pos lo =
        min_operations_loop0.body t1 t2 n pos lo := by
  intro pos lo
  by_cases hlt : (lo:ℕ) < (n:ℕ)
  · have hltU : lo < n := by exact_mod_cast hlt
    have hlt1 : (lo:ℕ) < s1.length := by rw [hlen1]; exact hlt
    have hlt2 : (lo:ℕ) < s2.length := by rw [hlen2]; exact hlt
    have hlt3 : (lo:ℕ) < t1.length := by rw [hlen3]; exact hlt
    have hlt4 : (lo:ℕ) < t2.length := by rw [hlen4]; exact hlt
    obtain ⟨vs1, hi_s1, hg_s1⟩ := index_usize_in_bounds (s := s1) lo hlt1
    obtain ⟨vs2, hi_s2, hg_s2⟩ := index_usize_in_bounds (s := s2) lo hlt2
    obtain ⟨wt1, hi_t1, hg_t1⟩ := index_usize_in_bounds (s := t1) lo hlt3
    obtain ⟨wt2, hi_t2, hg_t2⟩ := index_usize_in_bounds (s := t2) lo hlt4
    have hiff : (vs1 ≠ vs2) ↔ (wt1 ≠ wt2) := by
      have ha := hagree lo (Nat.zero_le _) hlt
      rw [hg_s1, hg_s2, hg_t1, hg_t2] at ha
      simpa only [ne_eq, Option.some.injEq] using ha
    have hval : (vs1 != vs2) = (wt1 != wt2) := by
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; exact hiff
    conv_lhs => rw [min_operations_loop0.body]
    conv_rhs => rw [min_operations_loop0.body]
    rw [if_pos hltU, if_pos hltU]
    simp only [hi_s1, hi_s2, hi_t1, hi_t2, Std.pure_bind]
    rw [show (vs1 != vs2) = (wt1 != wt2) from hval]
  · have hge : ¬ (lo < n) := by
      intro hlt'
      exact hlt (by exact_mod_cast hlt')
    conv_lhs => rw [min_operations_loop0.body]
    conv_rhs => rw [min_operations_loop0.body]
    rw [if_neg hge, if_neg hge]

/-- Loop0 congruence: the loop0 for `(s1,s2)` and `(t1,t2)` agree, provided the
    mismatch predicates agree from index `0` up to `n`. -/
theorem loop0_congr (s1 s2 t1 t2 : Slice Std.U8) (n : Std.Usize)
    (hlen1 : s1.length = (n:ℕ)) (hlen2 : s2.length = (n:ℕ))
    (hlen3 : t1.length = (n:ℕ)) (hlen4 : t2.length = (n:ℕ))
    (hagree : Agrees s1 s2 t1 t2 (n:ℕ) 0) :
    ∀ (pos : alloc.vec.Vec Std.I64) (lo : Std.Usize),
      min_operations_loop0 s1 s2 n pos lo =
        min_operations_loop0 t1 t2 n pos lo := by
  intro pos lo
  show min_operations_loop0 s1 s2 n pos lo = min_operations_loop0 t1 t2 n pos lo
  unfold min_operations_loop0
  congr 1
  funext x
  exact body_congr s1 s2 t1 t2 n hlen1 hlen2 hlen3 hlen4 hagree x.1 x.2

/-- The full `min_operations` computation agrees for `(s1,s2)` and `(t1,t2)`,
    provided their mismatch predicates agree from index `0`. -/
theorem min_operations_congr (s1 s2 t1 t2 : Slice Std.U8) (x : Std.I64)
    (hlen1 : s1.length = s2.length) (hlen2 : s1.length = t1.length)
    (hlen3 : s1.length = t2.length)
    (hagree : ∀ j, j < s1.length →
      (s1.get? j ≠ s2.get? j ↔ t1.get? j ≠ t2.get? j)) :
    min_operations s1 s2 x = min_operations t1 t2 x := by
  have hn : (s1.length : ℕ) = (t1.length : ℕ) ∧
      (s1.length : ℕ) = (t2.length : ℕ) := by
    exact ⟨hlen2, hlen3⟩
  have hagree0 : Agrees s1 s2 t1 t2 (s1.length : ℕ) 0 := by
    intro j _ hjn
    exact hagree j hjn
  have hloop := loop0_congr s1 s2 t1 t2 (Slice.len s1)
    rfl hlen1.symm hlen2.symm hlen3.symm hagree0
    (alloc.vec.Vec.new Std.I64) 0#usize
  show min_operations s1 s2 x = min_operations t1 t2 x
  unfold min_operations
  simp only []
  rw [hloop]
  congr 2
  show (Slice.len s1 : Std.Usize) = (Slice.len t1 : Std.Usize)
  exact Usize.ofNatCore.congr_simp _ _ hlen2 _

end MinOpsCongrAux

/-- Whenever min_operations(s1, s2, x) returns a result r and min_operations(t1, t2, x) returns a result r', r = r'.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2) = len(t1) = len(t2), 1 <= n <= 500, 1 <= x <= 500, every byte of s1, s2, t1, t2 is an ASCII code of '0' or '1' (48 or 49), and for every i with 0 <= i < n, s1[i] != s2[i] if and only if t1[i] != t2[i]. -/
theorem spec_11 (s1 s2 t1 t2 : Slice Std.U8) (x : Std.I64)
    (hlen1 : s1.length = s2.length)
    (hlen2 : s1.length = t1.length)
    (hlen3 : s1.length = t2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hbits3 : AllBits t1) (hbits4 : AllBits t2)
    (hmis : ∀ i, i < s1.length → (s1.get? i ≠ s2.get? i ↔ t1.get? i ≠ t2.get? i)) :
    ∀ r r', Aegis.MinOperations.min_operations s1 s2 x = ok r →
      Aegis.MinOperations.min_operations t1 t2 x = ok r' → r = r' := by
  intro r r' hr hr'
  have heq := MinOpsCongrAux.min_operations_congr s1 s2 t1 t2 x hlen1 hlen2 hlen3 hmis
  rw [heq] at hr
  have hok : (ok r : Result Std.I64) = ok r' := hr.symm.trans hr'
  exact Result.ok.injEq.mp hok

theorem spec_11_neg :
    ¬ (∀ (s1 s2 t1 t2 : Slice Std.U8) (x : Std.I64)
    (hlen1 : s1.length = s2.length)
    (hlen2 : s1.length = t1.length)
    (hlen3 : s1.length = t2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hbits3 : AllBits t1) (hbits4 : AllBits t2)
    (hmis : ∀ i, i < s1.length → (s1.get? i ≠ s2.get? i ↔ t1.get? i ≠ t2.get? i)), ∀ r r', Aegis.MinOperations.min_operations s1 s2 x = ok r →
      Aegis.MinOperations.min_operations t1 t2 x = ok r' → r = r') := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] }. Whenever min_operations(s1, s2, x) returns a result r and r != -1, there exists a finite sequence of allowed operations whose total cost is exactly r and which transforms s1 into s2. Allowed operations are: flip any two positions i and j of s1 at cost x, and flip positions i and i+1 of s1 at cost 1 for 0 <= i < n-1.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_12 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val ≠ -1 →
      ∃ ops : List Op, Transforms s1 s2 ops ∧ opsCost x.val ops = r.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val ≠ -1 →
      ∃ ops : List Op, Transforms s1 s2 ops ∧ opsCost x.val ops = r.val) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] }. Whenever min_operations(s1, s2, x) returns a result r and r != -1, every finite sequence of allowed operations that transforms s1 into s2 has total cost at least r.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_13 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val ≠ -1 →
      ∀ ops : List Op, Transforms s1 s2 ops → r.val ≤ opsCost x.val ops := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r → r.val ≠ -1 →
      ∀ ops : List Op, Transforms s1 s2 ops → r.val ≤ opsCost x.val ops) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] }. Assume x >= n - 1. If k = |M| is even and the elements of M in increasing order are a_0 < a_1 < ... < a_{k-1} (for k=0 the sum below is 0), then whenever min_operations(s1, s2, x) returns a result r, r = sum_{t=0,2,4,...,k-2} (a_{t+1} - a_t).
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, x >= n - 1, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_14 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hxn : ((s1.length : ℤ) - 1) ≤ x.val)
    (hk : Even (mismatchCount s1 s2)) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = consecutivePairSum (increasingElems (mismatchSet s1 s2)) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hxn : ((s1.length : ℤ) - 1) ≤ x.val)
    (hk : Even (mismatchCount s1 s2)), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val = consecutivePairSum (increasingElems (mismatchSet s1 s2))) := by
  sorry

/-- Whenever min_operations(s1, s2, x) returns a result r and min_operations(s2, s1, x) returns a result r', r = r'.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_15 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r r', Aegis.MinOperations.min_operations s1 s2 x = ok r →
      Aegis.MinOperations.min_operations s2 s1 x = ok r' → r = r' := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r r', Aegis.MinOperations.min_operations s1 s2 x = ok r →
      Aegis.MinOperations.min_operations s2 s1 x = ok r' → r = r') := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. If k is even and the elements of M in increasing order are a_0 < a_1 < ... < a_{k-1} (with k=0 giving the empty sum 0), then whenever min_operations(s1, s2, x) returns a result r, r <= sum_{t=0,2,4,...,k-2} min(x, a_{t+1} - a_t).
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_16 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val ≤ consecutivePairMinSum x.val (increasingElems (mismatchSet s1 s2)) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2)
    (hk : Even (mismatchCount s1 s2)), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      r.val ≤ consecutivePairMinSum x.val (increasingElems (mismatchSet s1 s2))) := by
  sorry

/-- Let M = { i | 0 <= i < n and s1[i] != s2[i] } and k = |M|. Whenever min_operations(s1, s2, x) returns a result r, r = -1 if and only if k is odd.
  Preconditions: Let n = len(s1). Assume len(s1) = len(s2), 1 <= n <= 500, 1 <= x <= 500, and for every i with 0 <= i < n, s1[i] and s2[i] are ASCII codes of '0' or '1' (48 or 49). -/
theorem spec_17 (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2) :
    ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (r.val = -1 ↔ Odd (mismatchCount s1 s2)) := by
  sorry

theorem spec_17_neg :
    ¬ (∀ (s1 s2 : Slice Std.U8) (x : Std.I64)
    (hlen : s1.length = s2.length)
    (hn1 : 1 ≤ s1.length) (hn2 : s1.length ≤ 500)
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 500)
    (hbits1 : AllBits s1) (hbits2 : AllBits s2), ∀ r, Aegis.MinOperations.min_operations s1 s2 x = ok r →
      (r.val = -1 ↔ Odd (mismatchCount s1 s2))) := by
  sorry

end AegisSpec.MinOperations
