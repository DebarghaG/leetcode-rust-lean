import Aegis.CanSplitArray.Code.Funs

/-
Proof of `spec_1` (check-if-it-is-possible-to-split-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanSplitLoop

/-!
Helper lemmas for reasoning about `can_split_array_loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.CanSplitArray

namespace Aeneas.Std

variable {α : Type} {β : Type}

/-- Fixpoint equation for `loop`. -/
theorem loop_eq (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with
        | cont y => loop body y
        | done y => ok y) := by
  conv_lhs => unfold loop
  rfl

/-- The platform word size is at least 32 bits. -/
theorem thirty_two_le_numBits : 32 ≤ UScalarTy.Usize.numBits := by
  have hb : (32 : ℕ) ≤ System.Platform.numBits := by
    unfold System.Platform.numBits
    rcases (System.Platform.getNumBits ()) with ⟨n, hn⟩
    rcases hn with h | h <;> subst h <;> norm_num
  calc (32 : ℕ) ≤ System.Platform.numBits := hb
    _ = UScalarTy.Usize.numBits := by rfl

theorem thirty_two_le_I64_numBits : 32 ≤ IScalarTy.I64.numBits := by
  have : IScalarTy.I64.numBits = 64 := by decide
  omega

/-- Reduction of `Usize` addition when the sum fits in the word. -/
theorem usize_add_ok (x y : Std.Usize)
    (h : (↑x : ℕ) + ↑y < 2 ^ UScalarTy.Usize.numBits) :
    (x + y : Result Std.Usize) =
      ok (UScalar.ofNatCore ((↑x : ℕ) + ↑y) h) := by
  rw [show (x + y : Result Std.Usize) = Std.UScalar.add x y from rfl]
  unfold Std.UScalar.add Std.UScalar.tryMk Std.UScalar.tryMkOpt
  have hbound : UScalar.check_bounds UScalarTy.Usize ((↑x : ℕ) + ↑y) = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]; exact h
  rw [dif_pos hbound]
  rfl

/-- Reduction of `I64` addition when the sum fits in the word. -/
theorem i64_add_ok (x y : Std.I64)
    (h : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (↑x : ℤ) + ↑y) ∧
        ((↑x : ℤ) + ↑y < 2 ^ (IScalarTy.I64.numBits - 1))) :
    (x + y : Result Std.I64) =
      ok (IScalar.ofIntCore ((↑x : ℤ) + ↑y) h) := by
  rw [show (x + y : Result Std.I64) = Std.IScalar.add x y from rfl]
  unfold Std.IScalar.add Std.IScalar.tryMk Std.IScalar.tryMkOpt
  have hbound : IScalar.check_bounds IScalarTy.I64 ((↑x : ℤ) + ↑y) = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq]; exact h
  rw [dif_pos hbound]
  rfl

/-- Reduction of `Slice.index_usize` for an in-range index. -/
theorem index_usize_ok {α : Type} (v : Std.Slice α) (i : Std.Usize)
    (h : (i : ℕ) < (Slice.val v).length) :
    Slice.index_usize v i = ok ((Slice.val v)[(i : ℕ)]'h) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem h]

/-- Value of `1#usize` as a natural number. -/
theorem one_usize_val : ((1#usize : Std.Usize) : ℕ) = 1 := by decide

/-- Reduction of `i + 1#usize` when the result fits in the word. -/
theorem usize_add_one_ok (i : Std.Usize)
    (h : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) =
      ok (UScalar.ofNatCore ((i : ℕ) + 1) h) := by
  have hone : ((1#usize : Std.Usize) : ℕ) = 1 := one_usize_val
  rw [usize_add_ok i (1#usize) (by rw [hone]; exact h)]
  rfl

/-- The "finds an adjacent pair with sum at least `m` starting from index `k`"
    predicate, with the necessary bounds carried explicitly. -/
def LoopFind (nums : Std.Slice I64) (m : Std.I64) (n : Std.Usize) (k : ℕ)
    (hn : (n : ℕ) = (Slice.val nums).length) : Prop :=
  if hk : k < (n : ℕ) - 1 then
    m.val ≤ ((Slice.val nums)[k]'(by omega)).val
          + ((Slice.val nums)[k + 1]'(by omega)).val
  else False

/-- Characterization of `can_split_array_loop`: starting from index `i`, the loop
    finds some adjacent pair with sum at least `m` iff there is such a pair at or
    beyond `i`. -/
theorem can_split_array_loop_spec
    (nums : Std.Slice I64) (m : Std.I64) (n : Std.Usize) (i : Std.Usize)
    (hn : (n : ℕ) = (Slice.val nums).length) (hn100 : (n : ℕ) ≤ 100)
    (hval_lo : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
        (1 : ℤ) ≤ ((Slice.val nums)[j]'hj).val)
    (hval_hi : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
        ((Slice.val nums)[j]'hj).val ≤ (100 : ℤ))
    (hi : (i : ℕ) ≤ (n : ℕ)) :
    (can_split_array_loop nums m n i = ok true) ↔
      ∃ k : ℕ, (i : ℕ) ≤ k ∧ LoopFind nums m n k hn := by
  suffices H : ∀ d : ℕ, ∀ (nn i : Std.Usize) (hn : (nn : ℕ) = (Slice.val nums).length)
      (hn100 : (nn : ℕ) ≤ 100)
      (hval_lo : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
          (1 : ℤ) ≤ ((Slice.val nums)[j]'hj).val)
      (hval_hi : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
          ((Slice.val nums)[j]'hj).val ≤ (100 : ℤ)),
      (i : ℕ) ≤ (nn : ℕ) → (nn : ℕ) - (i : ℕ) = d →
      ((can_split_array_loop nums m nn i = ok true) ↔
        ∃ k : ℕ, (i : ℕ) ≤ k ∧ LoopFind nums m nn k hn) by
    exact H _ n i hn hn100 hval_lo hval_hi hi rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro n i hn hn100 hval_lo hval_hi hi hd
    -- unfold one iteration of the loop
    rw [show can_split_array_loop nums m n i =
          (loop (fun i1 => can_split_array_loop.body nums m n i1) i) from rfl,
        loop_eq (fun i1 => can_split_array_loop.body nums m n i1) i]
    -- bound: i + 1 fits in the word
    have hbit : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have h32 := thirty_two_le_numBits
      have hi100 : (i : ℕ) ≤ 100 := le_trans hi hn100
      have hle101 : (i : ℕ) + 1 ≤ 101 := by omega
      calc (i : ℕ) + 1 ≤ 101 := hle101
        _ < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    by_cases hbn : (↑i : ℕ) + 1 < (↑n : ℕ)
    · -- i + 1 < n : the loop body takes the in-range branch
      have hival : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) = (i : ℕ) + 1 :=
        UScalar.ofNatCore_val_eq _
      have hi_lt : (i : ℕ) < (n : ℕ) := by omega
      have hi_len : (i : ℕ) < (Slice.val nums).length := by omega
      have hi1_len : (i : ℕ) + 1 < (Slice.val nums).length := by omega
      -- reductions of the two index lookups
      have hidx_i : Slice.index_usize nums i
          = ok ((Slice.val nums)[(i : ℕ)]'hi_len) := index_usize_ok nums i hi_len
      have hidx_i1 : Slice.index_usize nums (UScalar.ofNatCore ((i : ℕ) + 1) hbit)
          = ok ((Slice.val nums)[(i : ℕ) + 1]'hi1_len) := by
        have hbnd : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ)
            < (Slice.val nums).length := by rw [hival]; exact hi1_len
        exact index_usize_ok nums (UScalar.ofNatCore ((i : ℕ) + 1) hbit) hbnd
      -- the two indexed values
      set a := (Slice.val nums)[(i : ℕ)]'hi_len with ha_def
      set b := (Slice.val nums)[(i : ℕ) + 1]'hi1_len with hb_def
      have ha_lo : (1 : ℤ) ≤ a.val := hval_lo _ hi_len
      have ha_hi : a.val ≤ (100 : ℤ) := hval_hi _ hi_len
      have hb_lo : (1 : ℤ) ≤ b.val := hval_lo _ hi1_len
      have hb_hi : b.val ≤ (100 : ℤ) := hval_hi _ hi1_len
      -- reduction of the I64 addition a + b
      have hnumBits : IScalarTy.I64.numBits = 64 := by decide
      have hsum_lo : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val) := by
        rw [hnumBits]; norm_num; omega
      have hsum_hi : (a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
        rw [hnumBits]; norm_num; omega
      have hidx_ab : (a + b : Result Std.I64)
          = ok (IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩) :=
        i64_add_ok a b ⟨hsum_lo, hsum_hi⟩
      have hival : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) = (i : ℕ) + 1 :=
        UScalar.ofNatCore_val_eq _
      -- the condition `i1 < n` is true
      have hcond : (UScalar.ofNatCore ((i : ℕ) + 1) hbit < n) := by
        have hlt : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) < (n : ℕ) := by
          rw [hival]; exact_mod_cast hbn
        exact_mod_cast hlt
      -- compute the body to its value
      have hbody : can_split_array_loop.body nums m n i =
          if (IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64) >= m
          then ok (done true)
          else ok (cont (UScalar.ofNatCore ((i : ℕ) + 1) hbit)) := by
        unfold can_split_array_loop.body
        rw [show (i + 1#usize : Result Std.Usize) =
              ok (UScalar.ofNatCore ((i : ℕ) + 1) hbit) from usize_add_one_ok i hbit]
        rw [bind_ok]
        rw [if_pos hcond]
        rw [hidx_i, bind_ok, hidx_i1, bind_ok, hidx_ab, bind_ok]
      rw [hbody]
      by_cases hge : (IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64) >= m
      · -- sum ≥ m : loop returns ok true, witness k = i
        rw [if_pos hge]
        simp only [bind_ok]
        constructor
        · intro _
          refine ⟨i, le_refl _, ?_⟩
          unfold LoopFind
          have hik : (i : ℕ) < (n : ℕ) - 1 := by omega
          rw [dif_pos hik]
          -- the value of the pair equals a.val + b.val
          have hval_eq : ((IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64)).val
              = a.val + b.val := IScalar.ofInt_val_eq _
          show m.val ≤ a.val + b.val
          have hm : (m.val : ℤ) ≤ (IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64).val := by
            exact_mod_cast hge
          rw [hval_eq] at hm
          exact hm
        · intro _; trivial
      · -- sum < m : loop recurses at index i+1; use the induction hypothesis
        rw [if_neg hge]
        simp only [bind_ok]
        -- the recursive call equals can_split_array_loop nums m n (i+1)
        have hrec : loop (fun i1 => can_split_array_loop.body nums m n i1)
            (UScalar.ofNatCore ((i : ℕ) + 1) hbit)
            = can_split_array_loop nums m n (UScalar.ofNatCore ((i : ℕ) + 1) hbit) := rfl
        rw [hrec]
        -- apply IH with measure n - (i+1)
        have hIH := IH ((n : ℕ) - ((i : ℕ) + 1)) (by omega) n
            (UScalar.ofNatCore ((i : ℕ) + 1) hbit) hn hn100 hval_lo hval_hi
            (by rw [hival]; omega) rfl
        -- relate the index value to i+1
        have hidxval : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) = (i : ℕ) + 1 :=
          UScalar.ofNatCore_val_eq _
        rw [hidxval] at hIH
        rw [hIH]
        constructor
        · rintro ⟨k, hik, hkfind⟩
          exact ⟨k, by omega, hkfind⟩
        · rintro ⟨k, hik, hkfind⟩
          -- k cannot be i, because LoopFind at i is false here (sum < m)
          -- k ≥ i+1 always; the case k = i is contradictory
          rcases Nat.lt_or_ge (i : ℕ) k with hlt | hge'
          · exact ⟨k, by omega, hkfind⟩
          · -- k = i, derive contradiction
            exfalso
            have hkeq : k = (i : ℕ) := by omega
            subst hkeq
            -- LoopFind at i is false
            have hik_lt : (i : ℕ) < (n : ℕ) - 1 := by omega
            unfold LoopFind at hkfind
            rw [dif_pos hik_lt] at hkfind
            -- hkfind : m.val ≤ a.val + b.val, contradicting sum < m
            rw [← ha_def, ← hb_def] at hkfind
            -- hkfind : m.val ≤ a.val + b.val; but hge says otherwise
            have hval_eq : ((IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64)).val
                = a.val + b.val := IScalar.ofInt_val_eq _
            apply hge
            show (IScalar.ofIntCore (a.val + b.val) ⟨hsum_lo, hsum_hi⟩ : Std.I64) >= m
            have : (m.val : ℤ) ≤ ((IScalar.ofIntCore (a.val + b.val)
                ⟨hsum_lo, hsum_hi⟩ : Std.I64)).val := by rw [hval_eq]; exact hkfind
            exact_mod_cast this
    · -- i + 1 ≥ n : the loop body returns done false, and no k exists
      -- the body computes to `ok (done false)`
      have hival : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) = (i : ℕ) + 1 :=
        UScalar.ofNatCore_val_eq _
      have hbody : can_split_array_loop.body nums m n i = ok (done false) := by
        unfold can_split_array_loop.body
        rw [show (i + 1#usize : Result Std.Usize) =
              ok (UScalar.ofNatCore ((i : ℕ) + 1) hbit) from usize_add_one_ok i hbit]
        simp only [bind_ok]
        have hcond : ¬ (UScalar.ofNatCore ((i : ℕ) + 1) hbit < n) := by
          intro hlt
          apply hbn
          have hlt' : ((UScalar.ofNatCore ((i : ℕ) + 1) hbit : Std.Usize) : ℕ) < (n : ℕ) :=
            by exact_mod_cast hlt
          omega
        rw [if_neg hcond]
      -- LHS reduces to `(ok false = ok true)`, which is false
      rw [hbody]
      simp only [bind_ok]
      -- RHS is false: no k ≥ i with k < n - 1
      constructor
      · intro hcontra
        exact absurd hcontra (by simp)
      · rintro ⟨k, hik, hkfind⟩
        unfold LoopFind at hkfind
        by_cases hk : k < (n : ℕ) - 1
        · rw [dif_pos hk] at hkfind
          omega
        · rw [dif_neg hk] at hkfind
          exact hkfind.elim

end Aeneas.Std

end -- Aegis.CanSplitLoop

/-!
# Specifications of `Aegis.CanSplitArray.can_split_array`

LeetCode problem `check-if-it-is-possible-to-split-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CanSplitArray

namespace AegisSpec.CanSplitArray

def InRange (l : List I64) (lo hi : ℤ) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), lo ≤ (l[i]'h).val ∧ (l[i]'h).val ≤ hi

def AdjacentSumAtLeast (l : List I64) (m : I64) : Prop :=
  ∃ (i : ℕ) (h : i < l.length - 1),
    m.val ≤ (l[i]'(by omega)).val + (l[i+1]'(by omega)).val

def AdjacentSumsBelow (l : List I64) (m : I64) : Prop :=
  ∀ (i : ℕ) (h : i < l.length - 1),
    (l[i]'(by omega)).val + (l[i+1]'(by omega)).val < m.val

/-- Whenever can_split_array nums m returns a result r, r = true if and only if either n <= 2, or there exists an integer i with 0 <= i < n - 1 such that nums[i] + nums[i + 1] >= m.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. -/
theorem spec_1 (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r, can_split_array nums m = ok r →
      (r = true ↔ nums.val.length ≤ 2 ∨ AdjacentSumAtLeast nums.val m) := by
  intro r hr
  unfold can_split_array at hr
  simp only at hr
  have hlen : nums.len = nums.val.length := rfl
  split at hr
  · -- n <= 2 branch
    rename_i h
    simp only [Result.ok.injEq] at hr
    have hle2 : nums.val.length ≤ 2 := by
      have hcast : ((nums.len : Usize) : ℕ) ≤ ((2#usize : Usize) : ℕ) :=
        (Nat.cast_le (α := ℕ)).2 h
      simp only [show ((2#usize : Usize) : ℕ) = 2 from by decide] at hcast
      omega
    exact iff_of_true hr.symm (Or.inl hle2)
  · -- n > 2 branch
    rename_i h
    -- hr : can_split_array_loop nums m nums.len 0 = ok r
    -- prepare the hypotheses required by the loop characterization
    have hn : ((nums.len : Usize) : ℕ) = (Slice.val nums).length := rfl
    have hn100 : ((nums.len : Usize) : ℕ) ≤ 100 := by
      simpa [hn] using h_len_hi
    have hval_lo : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
        (1 : ℤ) ≤ ((Slice.val nums)[j]'hj).val := by
      intro j hj
      have := h_nums j hj
      exact this.1
    have hval_hi : ∀ j : ℕ, (hj : j < (Slice.val nums).length) →
        ((Slice.val nums)[j]'hj).val ≤ (100 : ℤ) := by
      intro j hj
      have := h_nums j hj
      exact this.2
    have hi : ((0#usize : Usize) : ℕ) ≤ ((nums.len : Usize) : ℕ) := by
      simp
    have hspec :=
      Aeneas.Std.can_split_array_loop_spec nums m nums.len 0#usize
        hn hn100 hval_lo hval_hi hi
    -- r = true iff the loop returns ok true
    have hiff1 : (r = true) ↔
        (can_split_array_loop nums m nums.len 0#usize = ok true) := by
      constructor
      · intro hrtrue; rw [hr, hrtrue]
      · intro heq; rw [hr] at heq; simpa using heq
    -- n > 2 means length > 2, so the `length ≤ 2` disjunct is false
    have hlen3 : ¬ (nums.val.length ≤ 2) := by
      intro hle
      apply h
      have hcast : ((nums.len : Usize) : ℕ) ≤ ((2#usize : Usize) : ℕ) := by
        have : ((nums.len : Usize) : ℕ) = nums.val.length := hn
        simp only [show ((2#usize : Usize) : ℕ) = 2 from by decide] at *
        omega
      exact_mod_cast hcast
    rw [hiff1, hspec]
    -- now relate the ∃-characterization to AdjacentSumAtLeast
    constructor
    · rintro ⟨k, _, hkfind⟩
      unfold LoopFind at hkfind
      have hk : k < (nums.len : ℕ) - 1 := by
        by_contra hc
        rw [dif_neg hc] at hkfind
        exact hkfind.elim
      rw [dif_pos hk] at hkfind
      right
      have hklen : k < (Slice.val nums).length - 1 := by
        have := hk
        rw [hn] at this
        exact this
      unfold AdjacentSumAtLeast
      exact ⟨k, hklen, hkfind⟩
    · rintro (hle2 | ⟨i, hi_lt, hval⟩)
      · exact absurd hle2 hlen3
      · refine ⟨i, Nat.zero_le _, ?_⟩
        unfold LoopFind
        have hik : i < (nums.len : ℕ) - 1 := by rw [hn]; exact hi_lt
        rw [dif_pos hik]
        exact hval

theorem spec_1_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r, can_split_array nums m = ok r →
      (r = true ↔ nums.val.length ≤ 2 ∨ AdjacentSumAtLeast nums.val m)) := by
  sorry

/-- The call can_split_array nums m returns a result r; it does not fail by panic, out-of-bounds indexing, or arithmetic overflow.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. -/
theorem spec_2 (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∃ r, can_split_array nums m = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∃ r, can_split_array nums m = ok r) := by
  sorry

/-- Whenever can_split_array nums m returns a result r, r = true.
  Preconditions: Let n = len(nums). n = 1; 1 <= nums[0] <= 100; and 1 <= m <= 200. -/
theorem spec_3 (nums : Slice I64) (m : I64)
    (h_len : nums.val.length = 1)
    (h_nums0_lo : 1 ≤ (nums.val[0]'(by omega)).val)
    (h_nums0_hi : (nums.val[0]'(by omega)).val ≤ 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r, can_split_array nums m = ok r → r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len : nums.val.length = 1)
    (h_nums0_lo : 1 ≤ (nums.val[0]'(by omega)).val)
    (h_nums0_hi : (nums.val[0]'(by omega)).val ≤ 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r, can_split_array nums m = ok r → r = true) := by
  sorry

/-- Whenever can_split_array nums m returns a result r, r = false.
  Preconditions: Let n = len(nums). n >= 3; for every i with 0 <= i < n, 1 <= nums[i] <= 100; and 1 <= m <= 200. For every integer i with 0 <= i < n - 1, nums[i] + nums[i + 1] < m. -/
theorem spec_4 (nums : Slice I64) (m : I64)
    (h_len : 3 ≤ nums.val.length)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200)
    (h_adj : AdjacentSumsBelow nums.val m) :
    ∀ r, can_split_array nums m = ok r → r = false := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice I64) (m : I64)
    (h_len : 3 ≤ nums.val.length)
    (h_nums : InRange nums.val 1 100)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200)
    (h_adj : AdjacentSumsBelow nums.val m), ∀ r, can_split_array nums m = ok r → r = false) := by
  sorry

/-- Whenever can_split_array nums m1 returns r1 and can_split_array nums m2 returns r2, if r1 = true then r2 = true.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100. Let m1 and m2 be integers with 1 <= m2 <= m1 <= 200. -/
theorem spec_5 (nums : Slice I64) (m1 m2 : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m2_lo : 1 ≤ m2.val) (h_m2_le_m1 : m2.val ≤ m1.val) (h_m1_hi : m1.val ≤ 200) :
    ∀ r1 r2, can_split_array nums m1 = ok r1 → can_split_array nums m2 = ok r2 →
      (r1 = true → r2 = true) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice I64) (m1 m2 : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_m2_lo : 1 ≤ m2.val) (h_m2_le_m1 : m2.val ≤ m1.val) (h_m1_hi : m1.val ≤ 200), ∀ r1 r2, can_split_array nums m1 = ok r1 → can_split_array nums m2 = ok r2 →
      (r1 = true → r2 = true)) := by
  sorry

/-- Whenever can_split_array nums m returns r and can_split_array nums' m returns r', if r = true then r' = true.
  Preconditions: Let n = len(nums). 1 <= n <= 100; for every i with 0 <= i < n, 1 <= nums[i] <= 100. Let nums' be another slice of length n such that 1 <= nums'[i] <= 100 and nums[i] <= nums'[i] for every i with 0 <= i < n. Let 1 <= m <= 200. -/
theorem spec_6 (nums nums' : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_len' : nums'.val.length = nums.val.length)
    (h_nums' : InRange nums'.val 1 100)
    (h_le : ∀ (i : ℕ) (h : i < nums.val.length),
      (nums.val[i]'h).val ≤ (nums'.val[i]'(by omega)).val)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200) :
    ∀ r r', can_split_array nums m = ok r → can_split_array nums' m = ok r' →
      (r = true → r' = true) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums nums' : Slice I64) (m : I64)
    (h_len_lo : 1 ≤ nums.val.length) (h_len_hi : nums.val.length ≤ 100)
    (h_nums : InRange nums.val 1 100)
    (h_len' : nums'.val.length = nums.val.length)
    (h_nums' : InRange nums'.val 1 100)
    (h_le : ∀ (i : ℕ) (h : i < nums.val.length),
      (nums.val[i]'h).val ≤ (nums'.val[i]'(by omega)).val)
    (h_m_lo : 1 ≤ m.val) (h_m_hi : m.val ≤ 200), ∀ r r', can_split_array nums m = ok r → can_split_array nums' m = ok r' →
      (r = true → r' = true)) := by
  sorry

end AegisSpec.CanSplitArray
