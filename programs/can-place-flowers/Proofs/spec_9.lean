import Aegis.CanPlaceFlowers.Code.Funs

/-
Proof of `spec_9` (can-place-flowers).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanPlaceFlowers.can_place_flowers`

LeetCode problem `can-place-flowers`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.CanPlaceFlowers

  set_option autoImplicit false
  set_option linter.unusedSimpArgs false
  set_option linter.deprecated false
  set_option linter.style.longLine false

  namespace AegisSpec.CanPlaceFlowers

  def plot (bed : List Std.I64) (i : ℕ) : ℤ := ((bed[i]?).map (fun x => x.val)).getD 0

  def plotZ (bed : List Std.I64) (i : ℤ) : ℤ := plot bed i.toNat

  def IsBinary (bed : List Std.I64) : Prop :=
    ∀ i, i < bed.length → plot bed i = 0 ∨ plot bed i = 1

  def NoAdjacentOnes (bed : List Std.I64) : Prop :=
    ∀ i, i + 1 < bed.length → ¬ (plot bed i = 1 ∧ plot bed (i + 1) = 1)

  def Feasible (bed : List Std.I64) (n : ℤ) : Prop :=
    ∃ S : Finset ℤ,
      (∀ i ∈ S, 0 ≤ i ∧ i < (bed.length : ℤ) ∧ plotZ bed i = 0) ∧
      (S.card : ℤ) = n ∧
      (∀ i ∈ S, ∀ j : ℤ, |j - i| = 1 → j ∉ S) ∧
      (∀ i ∈ S, (0 < i → plotZ bed (i - 1) = 0) ∧
        (i + 1 < (bed.length : ℤ) → plotZ bed (i + 1) = 0))

  def zeroCount (bed : List Std.I64) : ℕ :=
    (List.range bed.length).countP (fun i => decide (plot bed i = 0))

  def zeroRunLen (bed : List Std.I64) (s : ℕ) : ℕ :=
    ((bed.drop s).takeWhile (fun x => decide (x.val = 0))).length

  def capAt (bed : List Std.I64) (s : ℕ) : ℕ :=
    if s = 0 ∧ s + zeroRunLen bed s = bed.length then (zeroRunLen bed s + 1) / 2
    else if s = 0 ∨ s + zeroRunLen bed s = bed.length then zeroRunLen bed s / 2
    else (zeroRunLen bed s - 1) / 2

  def capacity (bed : List Std.I64) : ℕ :=
    (((List.range bed.length).filter
        (fun s => decide (plot bed s = 0 ∧ (s = 0 ∨ plot bed (s - 1) = 1)))).map
      (capAt bed)).sum

  theorem slice_val_length {α : Type} (s : Slice α) : s.val.length = s.leng :=
    Aeneas.Data.ListN.ListN_length s.list

  def revSlice (flowerbed : Slice Std.I64) : Slice Std.I64 :=
    ⟨flowerbed.val.reverse.length, Aeneas.Data.ListN.ListN.fromList flowerbed.val.reverse, by
      simpa [List.length_reverse, slice_val_length] using flowerbed.bound⟩

  /-- Whenever the function returns a result r, r = true if and only if there exists a set S of integers such that (1) for every i in S, 0 <= i < L and flowerbed[i] = 0; (2) S has exactly n elements; (3) for every i in S and every integer j with |j - i| = 1, j is not in S; and (4) for every i in S, if i > 0 then flowerbed[i-1] = 0, and if i+1 < L then flowerbed[i+1] = 0. Equivalently, r is true exactly when n flowers can be placed in empty plots so that no two placed flowers are adjacent and no placed flower is adjacent to an already existing flower.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L, with n interpreted as a natural number. -/
  theorem spec_1 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ Feasible flowerbed.val n.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ Feasible flowerbed.val n.val)) := by
    sorry

  /-- For every input satisfying the preconditions, the function returns a result r (a Boolean); it does not fail, panic, overflow, or access an index out of bounds.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L, with n interpreted as a natural number. -/
  theorem spec_2 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∃ r : Bool, can_place_flowers flowerbed n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∃ r : Bool, can_place_flowers flowerbed n = ok r) := by
    sorry

  /-- Whenever the function returns a result r, r = true. Equivalently, with zero new flowers the answer is always true.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = 0. -/
  theorem spec_3 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = 0) :
      ∀ r, can_place_flowers flowerbed n = ok r → r = true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = 0), ∀ r, can_place_flowers flowerbed n = ok r → r = true) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if there exists an index i such that 0 <= i < L, flowerbed[i] = 0, (i = 0 or flowerbed[i-1] = 0), and (i+1 = L or flowerbed[i+1] = 0). That is, r is true exactly when some empty plot has no adjacent existing flower.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = 1. -/
  theorem spec_4 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = 1) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ ∃ i : ℤ,
          0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
            (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
            (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = 1), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ ∃ i : ℤ,
            0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
              (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
              (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0))) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if L = 1 and flowerbed[0] = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and n = L. -/
  theorem spec_5 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hn : n.val = (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ flowerbed.val.length = 1 ∧ plot flowerbed.val 0 = 0) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hn : n.val = (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ flowerbed.val.length = 1 ∧ plot flowerbed.val 0 = 0)) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if n <= (L+1)//2, where // denotes integer division rounding down.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and for every i with 0 <= i < L, flowerbed[i] = 0. -/
  theorem spec_6 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hzero : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val ≤ (((flowerbed.val.length + 1) / 2 : ℕ) : ℤ)) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hzero : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val ≤ (((flowerbed.val.length + 1) / 2 : ℕ) : ℤ))) := by
    sorry

  /-- Whenever the function returns a result r, r = true if and only if (n = 0) or (n = 1 and flowerbed[0] = 0).
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and L = 1. -/
  theorem spec_7 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hlen : flowerbed.val.length = 1) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val = 0 ∨ (n.val = 1 ∧ plot flowerbed.val 0 = 0)) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hlen : flowerbed.val.length = 1), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val = 0 ∨ (n.val = 1 ∧ plot flowerbed.val 0 = 0))) := by
    sorry

  /-- Whenever the function returns a result r, if r = true then n <= Z, where Z is the number of indices i with 0 <= i < L and flowerbed[i] = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_8 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r → r = true →
        n.val ≤ (zeroCount flowerbed.val : ℤ) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r → r = true →
          n.val ≤ (zeroCount flowerbed.val : ℤ)) := by
    sorry

  -- Next index in the monadic add, when in bounds.
  theorem index_plus_one (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
      (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, h⟩ := by
    show UScalar.add i 1#usize = ok ⟨i.val + 1, h⟩
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
    have hb : decide (i.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true := by
      simp only [decide_eq_true_eq]
      simpa using h
    rw [dif_pos hb]
    rfl

  -- index_usize at an in-bounds index returns the element.
  theorem index_usize_eq (flowerbed : Slice Std.I64) (i : Std.Usize)
      (h : i.val < flowerbed.val.length) :
      Slice.index_usize flowerbed i = ok (flowerbed.val[i.val]) := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

  -- plot at an in-bounds index equals the element value.
  theorem plot_eq (bed : List Std.I64) (i : ℕ) (h : i < bed.length) :
      plot bed i = bed[i] := by
    unfold plot
    rw [List.getElem?_eq_getElem h]
    rfl

  /-- The loop, under saturation, never plants anything and returns `ok 0`. -/
  theorem loop_returns_zero (flowerbed : Slice Std.I64) (len : Std.Usize)
      (hlenEq : len.val = flowerbed.val.length)
      (hlen : len.val < 2 ^ UScalarTy.Usize.numBits)
      (hsat : ∀ i, i < len.val → plot flowerbed.val i = 0 →
        (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
          (i + 1 < len.val ∧ plot flowerbed.val (i + 1) = 1)) :
      ∀ (k : ℕ) (i : Std.Usize) (prev : Std.I64),
        len.val - i.val ≤ k →
        prev.val = (if i.val = 0 then 0 else plot flowerbed.val (i.val - 1)) →
        can_place_flowers_loop flowerbed len 0#i64 i prev = ok 0#i64 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro i prev hk hinv
      -- unfold one iteration, keeping the body opaque
      rw [can_place_flowers_loop.eq_def]
      rw [Aeneas.Std.loop.eq_def]
      simp only [Prod.fst, Prod.snd]
      by_cases hlt : i.val < len.val
      · -- in bounds: one iteration then recurse
        have hi_len : i < len := hlt
        have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
        have hcur : Slice.index_usize flowerbed i = ok (flowerbed.val[i.val]) :=
          index_usize_eq flowerbed i (hlenEq ▸ hlt)
        have hi1 : i + 1#usize = ok (⟨i.val + 1, hbound⟩ : Std.Usize) :=
          index_plus_one i hbound
        -- the value at the current plot
        have hcur_plot : plot flowerbed.val i.val = flowerbed.val[i.val] :=
          plot_eq flowerbed.val i.val (hlenEq ▸ hlt)
        -- the value at the next index
        have hi1val : (⟨i.val + 1, hbound⟩ : Std.Usize).val = i.val + 1 := rfl
        -- helper: the recursive step for the non-plant branches
        have hrec : ∀ (prev1 : Std.I64),
            prev1.val = flowerbed.val[i.val] →
            can_place_flowers_loop flowerbed len 0#i64
              (⟨i.val + 1, hbound⟩ : Std.Usize) prev1 = ok 0#i64 := by
          intro prev1 p1v
          have hinv1 : (prev1 : Std.I64).val =
              if (⟨i.val + 1, hbound⟩ : Std.Usize).val = 0 then 0
              else plot flowerbed.val ((⟨i.val + 1, hbound⟩ : Std.Usize).val - 1) := by
            simp only [hi1val, if_neg (by omega : ¬ i.val + 1 = 0)]
            rw [show i.val + 1 - 1 = i.val from rfl, hcur_plot]
            exact p1v
          have hmeas : len.val - (⟨i.val + 1, hbound⟩ : Std.Usize).val < k := by
            simp only [hi1val]; omega
          exact IH (len.val - (⟨i.val + 1, hbound⟩ : Std.Usize).val) hmeas
            (⟨i.val + 1, hbound⟩ : Std.Usize) prev1 (le_refl _) hinv1
        -- case analysis on whether the next index is in bounds
        by_cases hi1len : (⟨i.val + 1, hbound⟩ : Std.Usize) < len
        · -- next = index_usize i1
          have hi1lt : (⟨i.val + 1, hbound⟩ : Std.Usize).val < flowerbed.val.length := by
            have : (⟨i.val + 1, hbound⟩ : Std.Usize).val < len.val := hi1len
            omega
          have hnext_eq : (ok (flowerbed.val[(⟨i.val + 1, hbound⟩ : Std.Usize).val]) :
              Result Std.I64) = ok (flowerbed.val[i.val + 1]) := by
            simp only [hi1val]
          -- case analysis on prev, cur, next; the planting branch is impossible
          by_cases hp : prev = 0#i64
          · by_cases hc : (flowerbed.val[i.val] : Std.I64) = 0#i64
            · by_cases hn : (flowerbed.val[i.val + 1] : Std.I64) = 0#i64
              · -- planting branch: impossible under saturation
                exfalso
                have hcur0 : plot flowerbed.val i.val = 0 := by
                  rw [hcur_plot, hc]; simp
                rcases hsat i.val hlt hcur0 with ⟨_, hpre⟩ | ⟨_, hpost⟩
                · have hpv : (prev : Std.I64).val = plot flowerbed.val (i.val - 1) := by
                    rw [hinv]; simp only [if_neg (by omega : ¬ i.val = 0)]
                  rw [hp] at hpv
                  have hz : ((0#i64 : Std.I64)).val = 0 := by simp
                  rw [hz, hpre] at hpv
                  exact absurd hpv (by decide)
                · have hnp : plot flowerbed.val (i.val + 1) = flowerbed.val[i.val + 1] :=
                    plot_eq flowerbed.val (i.val + 1) (by omega)
                  rw [hpost] at hnp
                  have hv : (flowerbed.val[i.val + 1] : Std.I64).val = 1 := by
                    rw [← hnp]
                  rw [hn] at hv
                  exact absurd hv (by decide)
              · -- not planting: prev1 = cur, planted1 = 0
                have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
                    = ok (ControlFlow.cont ((0#i64),
                        (⟨i.val + 1, hbound⟩ : Std.Usize), (flowerbed.val[i.val] : Std.I64))) := by
                  unfold can_place_flowers_loop.body
                  simp only [if_pos hi_len, if_pos hi1len, if_pos hp, if_pos hc, if_neg hn,
                    bind_ok, hcur, hi1, index_usize_eq flowerbed _ hi1lt, hnext_eq]
                  rfl
                rw [hbody, bind_ok]
                exact hrec (flowerbed.val[i.val]) rfl
            · -- not planting (cur ≠ 0)
              have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
                  = ok (ControlFlow.cont ((0#i64),
                      (⟨i.val + 1, hbound⟩ : Std.Usize), (flowerbed.val[i.val] : Std.I64))) := by
                unfold can_place_flowers_loop.body
                simp only [if_pos hi_len, if_pos hi1len, if_pos hp, if_neg hc,
                  bind_ok, hcur, hi1, index_usize_eq flowerbed _ hi1lt, hnext_eq]
                rfl
              rw [hbody, bind_ok]
              exact hrec (flowerbed.val[i.val]) rfl
          · -- not planting (prev ≠ 0)
            have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
                = ok (ControlFlow.cont ((0#i64),
                    (⟨i.val + 1, hbound⟩ : Std.Usize), (flowerbed.val[i.val] : Std.I64))) := by
              unfold can_place_flowers_loop.body
              simp only [if_pos hi_len, if_pos hi1len, if_neg hp, bind_ok, hcur, hi1,
                index_usize_eq flowerbed _ hi1lt, hnext_eq]
              rfl
            rw [hbody, bind_ok]
            exact hrec (flowerbed.val[i.val]) rfl
        · -- next = ok 0 (out of range); planting impossible, so cur or prev ≠ 0
          have hnext_eq : (if (⟨i.val + 1, hbound⟩ : Std.Usize) < len
              then Slice.index_usize flowerbed (⟨i.val + 1, hbound⟩ : Std.Usize)
              else ok (0#i64)) = ok (0#i64) := by
            rw [if_neg hi1len]
          by_cases hp : prev = 0#i64
          · by_cases hc : (flowerbed.val[i.val] : Std.I64) = 0#i64
            · -- next = 0 because i1 ≥ len; hsat forces a neighbour = 1: contradiction
              exfalso
              have hcur0 : plot flowerbed.val i.val = 0 := by
                rw [hcur_plot, hc]; rfl
              rcases hsat i.val hlt hcur0 with ⟨_, hpre⟩ | ⟨hfor, hpost⟩
              · have hpv : (prev : Std.I64).val = plot flowerbed.val (i.val - 1) := by
                  rw [hinv]; simp only [if_neg (by omega : ¬ i.val = 0)]
                rw [hp] at hpv
                have hz : ((0#i64 : Std.I64)).val = 0 := by rfl
                rw [hz, hpre] at hpv
                exact absurd hpv (by decide)
              · exact absurd hfor (by simpa [hi1val] using hi1len)
            · -- not planting (cur ≠ 0)
              have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
                  = ok (ControlFlow.cont ((0#i64),
                      (⟨i.val + 1, hbound⟩ : Std.Usize), (flowerbed.val[i.val] : Std.I64))) := by
                unfold can_place_flowers_loop.body
                simp only [if_pos hi_len, if_neg hi1len, if_pos hp, if_neg hc,
                  bind_ok, hcur, hi1, hnext_eq]
                rfl
              rw [hbody, bind_ok]
              exact hrec (flowerbed.val[i.val]) rfl
          · -- not planting (prev ≠ 0)
            have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
                = ok (ControlFlow.cont ((0#i64),
                    (⟨i.val + 1, hbound⟩ : Std.Usize), (flowerbed.val[i.val] : Std.I64))) := by
              unfold can_place_flowers_loop.body
              simp only [if_pos hi_len, if_neg hi1len, if_neg hp,
                bind_ok, hcur, hi1, hnext_eq]
              rfl
            rw [hbody, bind_ok]
            exact hrec (flowerbed.val[i.val]) rfl
      · -- out of bounds: terminates with done 0
        have hne : ¬ (i < len) := by
          intro h; exact hlt h
        have hbody : can_place_flowers_loop.body flowerbed len 0#i64 i prev
            = ok (ControlFlow.done (0#i64)) := by
          unfold can_place_flowers_loop.body
          rw [if_neg hne]
        rw [hbody, bind_ok]



  /-- Whenever the function returns a result r, r = true if and only if n = 0.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); 0 <= n <= L; and for every i with 0 <= i < L, if flowerbed[i] = 0 then either (i > 0 and flowerbed[i-1] = 1) or (i+1 < L and flowerbed[i+1] = 1). -/
  theorem spec_9 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ))
      (hsat : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0 →
        (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
          (i + 1 < flowerbed.val.length ∧ plot flowerbed.val (i + 1) = 1)) :
      ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ n.val = 0) := by
    intro r hr
    -- the length Usize and its properties
    have hlenEq : (Slice.len flowerbed).val = flowerbed.val.length :=
      Slice.len_val flowerbed
    have hlen : (Slice.len flowerbed).val < 2 ^ UScalarTy.Usize.numBits :=
      UScalar.hmax flowerbed.len
    -- saturation phrased in terms of len.val
    have hsat' : ∀ i, i < (Slice.len flowerbed).val → plot flowerbed.val i = 0 →
        (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
          (i + 1 < (Slice.len flowerbed).val ∧ plot flowerbed.val (i + 1) = 1) := by
      intro i hi h0
      rw [hlenEq] at hi ⊢
      exact hsat i hi h0
    -- the loop returns 0
    have hloop : can_place_flowers_loop flowerbed (Slice.len flowerbed) 0#i64 0#usize 0#i64
        = ok 0#i64 := by
      apply loop_returns_zero flowerbed (Slice.len flowerbed) hlenEq hlen hsat'
      · exact Nat.le_refl _
      · simp
    -- unfold the wrapper function
    unfold can_place_flowers at hr
    simp only [hloop, bind_ok] at hr
    have hz0 : ((0#i64 : Std.I64)).val = 0 := by rfl
    -- the comparison `0#i64 ≥ n` is equivalent to `n.val = 0`
    have hkey : ((0#i64 : Std.I64) ≥ n) ↔ n.val = 0 := by
      have hequiv : ((0#i64 : Std.I64) ≥ n) ↔ (0#i64 : Std.I64).val ≥ n.val :=
        IScalar.le_equiv n (0#i64)
      rw [hequiv, hz0]
      omega
    by_cases hge : (0#i64 : Std.I64) ≥ n
    · -- then-branch: r = true and n = 0
      rw [if_pos hge] at hr
      have hrtrue : r = true := by
        simpa using hr.symm
      exact ⟨fun _ => hkey.mp hge, fun _ => hrtrue⟩
    · -- else-branch: r = false, and n ≠ 0
      rw [if_neg hge] at hr
      have hrfalse : r = false := by
        simpa using hr.symm
      constructor
      · intro h; exact absurd h (by rw [hrfalse]; decide)
      · intro hn0''
        exact absurd (hkey.mpr hn0'') hge

  theorem spec_9_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ))
        (hsat : ∀ i, i < flowerbed.val.length → plot flowerbed.val i = 0 →
          (0 < i ∧ plot flowerbed.val (i - 1) = 1) ∨
            (i + 1 < flowerbed.val.length ∧ plot flowerbed.val (i + 1) = 1)), ∀ r, can_place_flowers flowerbed n = ok r → (r = true ↔ n.val = 0)) := by
    sorry

  /-- Consider two invocations of the function on the same flowerbed, one with n1 and one with n2. Whenever both invocations return results r1 and r2, if r2 = true then r1 = true. Equivalently, feasibility is downward monotone in the requested number of flowers.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and let n1 and n2 be integers with 0 <= n1 <= n2 <= L. -/
  theorem spec_10 (flowerbed : Slice Std.I64) (n1 n2 : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn1 : 0 ≤ n1.val)
      (hle : n1.val ≤ n2.val)
      (hn2 : n2.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r1 r2, can_place_flowers flowerbed n1 = ok r1 →
        can_place_flowers flowerbed n2 = ok r2 → r2 = true → r1 = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n1 n2 : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn1 : 0 ≤ n1.val)
        (hle : n1.val ≤ n2.val)
        (hn2 : n2.val ≤ (flowerbed.val.length : ℤ)), ∀ r1 r2, can_place_flowers flowerbed n1 = ok r1 →
          can_place_flowers flowerbed n2 = ok r2 → r2 = true → r1 = true) := by
    sorry

  /-- Whenever the invocation on G with n returns true and the invocation on F with n returns a result rF, rF = true. In other words, adding existing flowers, changing some 0s to 1s while preserving the no-adjacent-flowers rule, cannot make a placement possible that was not possible with fewer existing flowers.
    Preconditions: Let F = flowerbed and L = len(F). Assume: 1 <= L; for every i with 0 <= i < L, F[i] is either 0 or 1; for every i with 0 <= i < L-1, not (F[i] = 1 and F[i+1] = 1). Let G be another slice of i64 of length L satisfying: for every i with 0 <= i < L, G[i] is 0 or 1; for every i with 0 <= i < L-1, not (G[i] = 1 and G[i+1] = 1); and for every i with 0 <= i < L, F[i] = 1 implies G[i] = 1. Assume 0 <= n <= L. -/
  theorem spec_11 (F G : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ F.val.length)
      (hFbin : IsBinary F.val)
      (hFno : NoAdjacentOnes F.val)
      (hGlen : G.val.length = F.val.length)
      (hGbin : IsBinary G.val)
      (hGno : NoAdjacentOnes G.val)
      (hmono : ∀ i, i < F.val.length → plot F.val i = 1 → plot G.val i = 1)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (F.val.length : ℤ)) :
      ∀ rF, can_place_flowers G n = ok true → can_place_flowers F n = ok rF → rF = true := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (F G : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ F.val.length)
        (hFbin : IsBinary F.val)
        (hFno : NoAdjacentOnes F.val)
        (hGlen : G.val.length = F.val.length)
        (hGbin : IsBinary G.val)
        (hGno : NoAdjacentOnes G.val)
        (hmono : ∀ i, i < F.val.length → plot F.val i = 1 → plot G.val i = 1)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (F.val.length : ℤ)), ∀ rF, can_place_flowers G n = ok true → can_place_flowers F n = ok rF → rF = true) := by
    sorry

  /-- Let rev be the slice of length L defined by rev[i] = flowerbed[L-1-i] for every 0 <= i < L. Whenever the invocation on flowerbed with n and the invocation on rev with n return results r and r_rev, r = r_rev.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_12 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r r_rev, can_place_flowers flowerbed n = ok r →
        can_place_flowers (revSlice flowerbed) n = ok r_rev → r = r_rev := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r r_rev, can_place_flowers flowerbed n = ok r →
          can_place_flowers (revSlice flowerbed) n = ok r_rev → r = r_rev) := by
    sorry

  /-- Whenever the invocation with n returns true, there exists an index i such that 0 <= i < L, flowerbed[i] = 0, (i = 0 or flowerbed[i-1] = 0), (i+1 = L or flowerbed[i+1] = 0), and the invocation on the same flowerbed with n-1 returns true. Thus a true answer for n witnesses one safe plot whose planting reduces the problem to a true answer for n-1.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 1 <= n <= L. -/
  theorem spec_13 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 1 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      can_place_flowers flowerbed n = ok true →
        ∃ (i : ℤ) (n' : Std.I64),
          0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
            (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
            (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0) ∧
            n'.val = n.val - 1 ∧
            can_place_flowers flowerbed n' = ok true := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 1 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), can_place_flowers flowerbed n = ok true →
          ∃ (i : ℤ) (n' : Std.I64),
            0 ≤ i ∧ i < (flowerbed.val.length : ℤ) ∧ plotZ flowerbed.val i = 0 ∧
              (i = 0 ∨ plotZ flowerbed.val (i - 1) = 0) ∧
              (i + 1 = (flowerbed.val.length : ℤ) ∨ plotZ flowerbed.val (i + 1) = 0) ∧
              n'.val = n.val - 1 ∧
              can_place_flowers flowerbed n' = ok true) := by
    sorry

  /-- Let C be defined as follows. Consider every maximal interval [s,e] of indices such that flowerbed[i] = 0 for all s <= i <= e, s = 0 or flowerbed[s-1] = 1, and e = L-1 or flowerbed[e+1] = 1. For such an interval let m = e-s+1 and assign capacity c = (m+1)//2 if s = 0 and e = L-1; c = m//2 if exactly one of s = 0 and e = L-1 holds; and c = (m-1)//2 if s > 0 and e < L-1. Let C be the sum of c over all such intervals, with C = 0 if there are no zero intervals. Whenever the function returns a result r, r = true if and only if n <= C. Here // denotes integer division rounding down.
    Preconditions: Let L = len(flowerbed). Assume: 1 <= L; for every i with 0 <= i < L, flowerbed[i] is either 0 or 1; for every i with 0 <= i < L-1, not (flowerbed[i] = 1 and flowerbed[i+1] = 1); and 0 <= n <= L. -/
  theorem spec_14 (flowerbed : Slice Std.I64) (n : Std.I64)
      (hL : 1 ≤ flowerbed.val.length)
      (hbin : IsBinary flowerbed.val)
      (hno : NoAdjacentOnes flowerbed.val)
      (hn0 : 0 ≤ n.val)
      (hnL : n.val ≤ (flowerbed.val.length : ℤ)) :
      ∀ r, can_place_flowers flowerbed n = ok r →
        (r = true ↔ n.val ≤ (capacity flowerbed.val : ℤ)) := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (flowerbed : Slice Std.I64) (n : Std.I64)
        (hL : 1 ≤ flowerbed.val.length)
        (hbin : IsBinary flowerbed.val)
        (hno : NoAdjacentOnes flowerbed.val)
        (hn0 : 0 ≤ n.val)
        (hnL : n.val ≤ (flowerbed.val.length : ℤ)), ∀ r, can_place_flowers flowerbed n = ok r →
          (r = true ↔ n.val ≤ (capacity flowerbed.val : ℤ))) := by
    sorry

  end AegisSpec.CanPlaceFlowers
