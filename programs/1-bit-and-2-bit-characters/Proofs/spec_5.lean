import Aegis.IsOneBitCharacter.Code.Funs

/-
Proof of `spec_5` (1-bit-and-2-bit-characters).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsOneBitCharacter.OneBitHelpers

/-!
Helper lemmas for the 1-bit character problem.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsOneBitCharacter

namespace Dev.OneBit

/-- The natural-number value of a `Std.Usize`. -/
def uval (a : Std.Usize) : ℕ := a.bv.toFin.val

theorem uval_lt (a : Std.Usize) : uval a < 2 ^ UScalarTy.Usize.numBits := by
  exact a.bv.toFin.isLt

/-- The value of `ofNatCore`. -/
theorem uval_ofNatCore {x : ℕ} (h : x < 2 ^ UScalarTy.Usize.numBits) :
    uval (UScalar.ofNatCore x h) = x := rfl

/-- Addition of small `Std.Usize` values succeeds. -/
theorem add_eq_ok (a b : Std.Usize)
    (h : uval a + uval b < 2 ^ UScalarTy.Usize.numBits) :
    a + b = ok (UScalar.ofNatCore (uval a + uval b) h) := by
  show Aeneas.Std.UScalar.add a b = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  simp only [decide_eq_true_eq]
  rw [dite_eq_left]
  · rfl
  · exact h

theorem uval_one : uval (1#usize : Std.Usize) = 1 := rfl
theorem uval_two : uval (2#usize : Std.Usize) = 2 := rfl

theorem lt_iff_uval (a b : Std.Usize) : a < b ↔ uval a < uval b := by rfl

/-- `uval` injective: equal values imply equal `Std.Usize`. -/
theorem uval_inj {a b : Std.Usize} (h : uval a = uval b) : a = b :=
  UScalar.val_eq_imp_iff.mpr h

/-- `uval` is monotone. -/
theorem uval_mono {a b : Std.Usize} (h : a ≤ b) : uval a ≤ uval b := by
  rcases lt_or_eq_of_le h with h | h
  · exact le_of_lt ((lt_iff_uval a b).mp h)
  · subst h; rfl

-- body base case
theorem body_base (bits : Slice Std.I64) (n i : Std.Usize)
    (i1 : Std.Usize) (hadd : i + 1#usize = ok i1) (h : ¬ (i1 < n)) :
    is_one_bit_character_loop.body bits n i = ok (ControlFlow.done i) := by
  unfold is_one_bit_character_loop.body
  rw [hadd]
  simp only [bind_ok]
  rw [if_neg h]

-- body step case (bit nonzero)
theorem body_step (bits : Slice Std.I64) (n i : Std.Usize)
    (i1 i3 : Std.Usize) (hadd : i + 1#usize = ok i1) (hcond : i1 < n)
    (i2 : Std.I64) (hidx : bits.index_usize i = ok i2) (hne : i2 ≠ (0#i64))
    (hadd2 : i + 2#usize = ok i3) :
    is_one_bit_character_loop.body bits n i = ok (ControlFlow.cont i3) := by
  unfold is_one_bit_character_loop.body
  rw [hadd, bind_ok, if_pos hcond, hidx, bind_ok]
  rw [if_neg hne, hadd2]
  simp only [bind_ok]

-- one unfolding of the loop fixed point
theorem loop_fix_cont (bits : Slice Std.I64) (n i : Std.Usize)
    (i3 : Std.Usize) (hbody : is_one_bit_character_loop.body bits n i = ok (ControlFlow.cont i3)) :
    is_one_bit_character_loop bits n i = is_one_bit_character_loop bits n i3 := by
  conv_lhs => unfold is_one_bit_character_loop; delta loop
  rw [Lean.Order.fix_eq]
  simp only []
  rw [hbody]
  simp only [bind_ok]
  conv_rhs => unfold is_one_bit_character_loop; delta loop

theorem loop_fix_done (bits : Slice Std.I64) (n i : Std.Usize)
    (i1 : Std.Usize) (hadd : i + 1#usize = ok i1) (h : ¬ (i1 < n)) :
    is_one_bit_character_loop bits n i = ok i := by
  conv_lhs => unfold is_one_bit_character_loop; delta loop
  rw [Lean.Order.fix_eq]
  simp only []
  rw [body_base bits n i i1 hadd h]
  simp only [bind_ok]

-- loop base case
theorem loop_base (bits : Slice Std.I64) (n i : Std.Usize)
    (i1 : Std.Usize) (hadd : i + 1#usize = ok i1) (h : ¬ (i1 < n)) :
    is_one_bit_character_loop bits n i = ok i :=
  loop_fix_done bits n i i1 hadd h

example : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
  have h : (↑(System.Platform.getNumBits ()) : ℕ) = 32 ∨ (↑(System.Platform.getNumBits ()) : ℕ) = 64 :=
    (System.Platform.getNumBits ()).property
  exact h

theorem numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  have hge : (↑(System.Platform.getNumBits ()) : ℕ) = UScalarTy.Usize.numBits := rfl
  rcases (System.Platform.getNumBits ()).property with h | h
  · rw [← hge, h]
  · rw [← hge, h]; norm_num

/-- Large enough bound: any value below 2^32 is safe. -/
theorem big_bound : (1001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  calc (1001 : ℕ) < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) numBits_ge

/-- Computing `i + 1` as a `Std.Usize` when the value is small. -/
theorem add_one_eq_ok (i : Std.Usize) (v : ℕ) (hv : uval i + 1 = v)
    (h : v < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok (UScalar.ofNatCore v h) := by
  have hb : uval i + uval (1#usize : Std.Usize) < 2 ^ UScalarTy.Usize.numBits := by
    rw [uval_one, hv]; exact h
  rw [add_eq_ok i (1#usize) hb]
  have : uval i + uval (1#usize : Std.Usize) = v := by rw [uval_one, hv]
  subst this
  rfl

/-- Computing `i + 2` as a `Std.Usize` when the value is small. -/
theorem add_two_eq_ok (i : Std.Usize) (v : ℕ) (hv : uval i + 2 = v)
    (h : v < 2 ^ UScalarTy.Usize.numBits) :
    i + 2#usize = ok (UScalar.ofNatCore v h) := by
  have hb : uval i + uval (2#usize : Std.Usize) < 2 ^ UScalarTy.Usize.numBits := by
    rw [uval_two, hv]; exact h
  rw [add_eq_ok i (2#usize) hb]
  have : uval i + uval (2#usize : Std.Usize) = v := by rw [uval_two, hv]
  subst this
  rfl

/-- Step lemma: when the bit at `i` is nonzero and `i+1 < n`, the loop jumps to `i+2`. -/
theorem loop_step (bits : Slice Std.I64) (n i : Std.Usize)
    (i1 i3 : Std.Usize) (hadd : i + 1#usize = ok i1) (hcond : i1 < n)
    (i2 : Std.I64) (hidx : bits.index_usize i = ok i2) (hne : i2 ≠ (0#i64))
    (hadd2 : i + 2#usize = ok i3) :
    is_one_bit_character_loop bits n i = is_one_bit_character_loop bits n i3 := by
  rw [loop_fix_cont bits n i i3 (body_step bits n i i1 i3 hadd hcond i2 hidx hne hadd2)]

theorem index_usize_some (bits : Slice Std.I64) (i : Std.Usize) (x : Std.I64)
    (hx : bits.val[i]? = some x) :
    Slice.index_usize bits i = ok x := by
  unfold Slice.index_usize
  rw [show bits[i]? = bits.val[i]? from rfl, hx]

/-- Characterization of the loop starting from index with value `a`, when all bits
    from `a` up to `n-2` are `1`.  It terminates at value `n-1` (if the gap is even)
    or `n` (if the gap is odd). -/
theorem loop_char (bits : Slice Std.I64) (n : Std.Usize) (hn1 : 1 ≤ uval n)
    (hn_small : uval n ≤ 1000) :
    ∀ (g a : ℕ) (i : Std.Usize), uval i = a → a ≤ uval n - 1 →
      uval n - 1 - a = g →
      (∀ b, a ≤ b → b < uval n - 1 → bits.val[b]? = some (1#i64)) →
      ∃ v : ℕ, ∃ hv : v < 2 ^ UScalarTy.Usize.numBits,
        is_one_bit_character_loop bits n i = ok (UScalar.ofNatCore v hv) ∧
        ((uval n - 1 - a) % 2 = 0 → v = uval n - 1) ∧
        ((uval n - 1 - a) % 2 = 1 → v = uval n) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a i hi ha hg hall
    rcases Nat.eq_zero_or_pos g with hg0 | hgpos
    · -- gap 0: a = uval n - 1, loop terminates immediately
      have haeq : a = uval n - 1 := by omega
      have hult : uval n < 2 ^ UScalarTy.Usize.numBits := uval_lt n
      have hbound : a < 2 ^ UScalarTy.Usize.numBits := by omega
      -- i + 1 has value uval n, not < n
      have hadd : i + 1#usize = ok (UScalar.ofNatCore (uval n) hult) := by
        apply add_one_eq_ok i (uval n)
        omega
      have hnotlt : ¬ (UScalar.ofNatCore (uval n) hult < n) := by
        rw [lt_iff_uval, uval_ofNatCore]
        omega
      refine ⟨a, hbound, ?_, ?_, ?_⟩
      · -- loop = ok of value a
        have hb := loop_base bits n i _ hadd hnotlt
        rw [hb]
        exact congrArg ok (uval_inj (by rw [uval_ofNatCore]; exact hi))
      · intro hpar; omega
      · intro hpar; omega
    · -- gap ≥ 1: a < uval n - 1, step by 2
      have hult : uval n < 2 ^ UScalarTy.Usize.numBits := uval_lt n
      have ha_lt : a < uval n - 1 := by omega
      have ha2 : a ≤ uval n - 2 := by omega
      have hi_lt : uval i < 2 ^ UScalarTy.Usize.numBits := uval_lt i
      have hub : uval i + 2 < 2 ^ UScalarTy.Usize.numBits := by omega
      -- bit at index i is 1
      have hbit : bits.val[i]? = some (1#i64) := by
        have hh := hall a (le_refl a) ha_lt
        rw [← hi] at hh
        exact hh
      -- step +1
      have hadd1 : i + 1#usize = ok (UScalar.ofNatCore (uval i + 1) (by omega)) := by
        apply add_one_eq_ok i (uval i + 1) rfl
      have hcond : (UScalar.ofNatCore (uval i + 1) (by omega)) < n := by
        rw [lt_iff_uval, uval_ofNatCore]; omega
      -- index read
      have hidx : bits.index_usize i = ok (1#i64) := index_usize_some bits i _ hbit
      have hne : (1#i64 : Std.I64) ≠ (0#i64) := by decide
      -- step +2
      have hadd2 : i + 2#usize = ok (UScalar.ofNatCore (uval i + 2) (by omega)) := by
        apply add_two_eq_ok i (uval i + 2) rfl
      -- do one step
      rw [loop_step bits n i _ _ hadd1 hcond (1#i64) hidx hne hadd2]
      -- now evaluate loop at i3 with value uval i + 2
      set i3 : Std.Usize := UScalar.ofNatCore (uval i + 2) (by omega) with hi3def
      have hi3val : uval i3 = uval i + 2 := by rw [hi3def, uval_ofNatCore]
      rcases Nat.lt_or_ge (uval i + 2) (uval n - 1) with hrec | hbase
      · -- recurse: gap at i3 is positive
        have hg2 : uval n - 1 - (uval i + 2) < g := by omega
        obtain ⟨v, hv, hloop, hp1, hp2⟩ := ih (uval n - 1 - (uval i + 2)) hg2 (uval i + 2) i3
          (by rw [hi3val]) (by omega) rfl (by
            intro b hb1 hb2
            exact hall b (by omega) hb2)
        refine ⟨v, hv, hloop, ?_, ?_⟩
        · intro hc; apply hp1; omega
        · intro hc; apply hp2; omega
      · -- boundary: uval i + 2 ≥ uval n - 1, so loop terminates at i3
        have hbound2 : uval i + 2 < 2 ^ UScalarTy.Usize.numBits := by omega
        have hub3 : uval i + 3 < 2 ^ UScalarTy.Usize.numBits := by
          have := big_bound
          omega
        -- i3 + 1 has value uval i + 3
        have hadd3 : i3 + 1#usize = ok (UScalar.ofNatCore (uval i + 3) hub3) :=
          add_one_eq_ok i3 (uval i + 3) (by rw [hi3val]) hub3
        have hnotlt : ¬ (UScalar.ofNatCore (uval i + 3) hub3 < n) := by
          rw [lt_iff_uval, uval_ofNatCore]; omega
        have hbase_eq := loop_base bits n i3 _ hadd3 hnotlt
        refine ⟨uval i + 2, hbound2, ?_, ?_, ?_⟩
        · rw [hbase_eq, hi3def]
        · intro hc; omega
        · intro hc; omega

theorem uval_slice_len (bits : Slice Std.I64) :
    uval (Slice.len bits) = bits.val.length := by
  unfold Slice.len
  rfl

/-- The addition `i + 1` as a `Result` succeeds when the value is below the modulus. -/
theorem add_one_result_ok (i : Std.Usize) (h : uval i + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (UScalar.ofNatCore (uval i + 1) h) := by
  rw [add_eq_ok i (1#usize) (by rw [uval_one]; omega)]
  congr 1

/-- Unfolding of the top-level function given the loop result. -/
theorem is_one_bit_character_eq_loop (bits : Slice Std.I64) (i : Std.Usize)
    (hloop : is_one_bit_character_loop bits (Slice.len bits) 0#usize = ok i)
    (hbound : uval i + 1 < 2 ^ UScalarTy.Usize.numBits) :
    is_one_bit_character bits =
      ok (decide ((UScalar.ofNatCore (uval i + 1) hbound : Std.Usize) = Slice.len bits)) := by
  unfold is_one_bit_character
  simp only [hloop, bind_ok, add_one_result_ok i hbound]

end Dev.OneBit

end -- Aegis.IsOneBitCharacter.OneBitHelpers

/-!
# Specifications of `Aegis.IsOneBitCharacter.is_one_bit_character`

LeetCode problem `1-bit-and-2-bit-characters`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsOneBitCharacter

def bitAt (l : List Std.I64) (i : ℕ) : Option ℤ := (l[i]?).map (fun x => x.val)

def suffixOnesLen (l : List Std.I64) : ℕ :=
  (l.dropLast.reverse.takeWhile (fun x => x.val = 1)).length

def mkSlice (l : List Std.I64) (h : l.length ≤ Std.Usize.max) : Slice Std.I64 :=
  ⟨l.length, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem mkSlice_val (l : List Std.I64) (h : l.length ≤ Std.Usize.max) :
    (mkSlice l h).val = l := by
  simp [mkSlice, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

def dropSlice (bits : Slice Std.I64) (i : ℕ) : Slice Std.I64 :=
  mkSlice (bits.val.drop i) (by
    have hlen : bits.val.length = bits.leng := by
      simpa [Slice.val] using Aeneas.Data.ListN.ListN_length bits.list
    have hbound := bits.bound
    simp only [List.length_drop]
    omega)

@[simp] theorem dropSlice_val (bits : Slice Std.I64) (i : ℕ) :
    (dropSlice bits i).val = bits.val.drop i := by
  simp [dropSlice]

def consSlice (x y : Std.I64) (bits : Slice Std.I64)
    (h : bits.val.length + 2 ≤ Std.Usize.max) : Slice Std.I64 :=
  mkSlice (x :: y :: bits.val) (by
    simp only [List.length_cons]
    omega)

@[simp] theorem consSlice_val (x y : Std.I64) (bits : Slice Std.I64)
    (h : bits.val.length + 2 ≤ Std.Usize.max) :
    (consSlice x y bits h).val = x :: y :: bits.val := by
  simp [consSlice]

def blocksFrom (start : ℕ) : List Std.I64 → List (ℕ × ℕ)
  | [] => []
  | [_] => [(start, 1)]
  | a :: b :: rest =>
      if a.val = 0 then
        (start, 1) :: blocksFrom (start + 1) (b :: rest)
      else
        (start, 2) :: blocksFrom (start + 2) rest

def blocks (l : List Std.I64) : List (ℕ × ℕ) := blocksFrom 0 l

def finalBlock (l : List Std.I64) : Option (ℕ × ℕ) := (blocks l).reverse.head?

def EndsWithOneBitBlock (l : List Std.I64) (n : ℕ) : Prop :=
  finalBlock l = some (n - 1, 1)

def EndsWithTwoBitBlock (l : List Std.I64) (n : ℕ) : Prop :=
  finalBlock l = some (n - 2, 2)

/-- The function returns a result r (it does not fail). Let k be the unique integer with 0 <= k <= n-1 such that bits[j] = 1 for every j with n-1-k <= j <= n-2, and either n-1-k = 0 or bits[n-2-k] = 0; this k is the length of the maximal contiguous suffix of 1s immediately before the final 0. Then r = true if and only if k is even. Equivalently, in the unique decomposition of the whole array into contiguous blocks each equal to [0], [1,0], or [1,1], r = true exactly when the final block is the one-bit block [0] at index n-1, and r = false exactly when the final block is the two-bit block [1,0] at indices n-2 and n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_1 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ suffixOnesLen bits.val % 2 = 0) ∧
      (r = true ↔ EndsWithOneBitBlock bits.val n) ∧
      (r = false ↔ EndsWithTwoBitBlock bits.val n) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ suffixOnesLen bits.val % 2 = 0) ∧
      (r = true ↔ EndsWithOneBitBlock bits.val n) ∧
      (r = false ↔ EndsWithTwoBitBlock bits.val n)) := by
  sorry

/-- The function returns a result r and does not fail (no panic, overflow, out-of-bounds access, or other failure) for every input satisfying the preconditions.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_2 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r) := by
  sorry

/-- The function returns true.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n = 1. -/
theorem spec_3 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : n = 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : n = 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = true) := by
  sorry

/-- The function returns false.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 2, bits[n-2] = 1, and (n = 2 or bits[n-3] = 0). -/
theorem spec_4 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (hpenult : bitAt bits.val (n - 2) = some 1)
    (hprev : n = 2 ∨ bitAt bits.val (n - 3) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = false := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (hpenult : bitAt bits.val (n - 2) = some 1)
    (hprev : n = 2 ∨ bitAt bits.val (n - 3) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = false) := by
  sorry

/-- Characterisation of `bitAt = some 1` in terms of the underlying list lookup. -/
theorem bitAt_eq_some_one {l : List Std.I64} {i : ℕ} :
    bitAt l i = some 1 ↔ l[i]? = some (1#i64) := by
  unfold bitAt
  constructor
  · intro h
    cases hl : l[i]? with
    | none => simp [hl] at h
    | some x =>
        rw [hl] at h
        simp only [Option.map_some] at h
        have hx : x.val = (1 : ℤ) := Option.some.inj h
        have hval : (1#i64 : Std.I64).val = (1 : ℤ) := rfl
        have : x = (1#i64 : Std.I64) := IScalar.val_eq_imp x (1#i64) (by rw [hx, hval])
        rw [this]
  · intro h; rw [h]; rfl

/-- The function returns true if and only if n is odd.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. For every i with 0 <= i < n-1, bits[i] = 1. -/
theorem spec_5 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1) := by
  -- abbreviate the length as a Usize
  set n' : Std.Usize := Slice.len bits with hn'def
  have hun' : Dev.OneBit.uval n' = n := by
    rw [hn'def, Dev.OneBit.uval_slice_len, hlen]
  have hn1 : 1 ≤ Dev.OneBit.uval n' := by rw [hun']; exact hpos
  have hn_small : Dev.OneBit.uval n' ≤ 1000 := by rw [hun']; exact hle
  -- all bits below n-1 are 1, expressed as list lookups
  have hbits1 : ∀ b, b < Dev.OneBit.uval n' - 1 → bits.val[b]? = some (1#i64) := by
    intro b hb
    have hb_lt : b < n - 1 := by omega
    exact (bitAt_eq_some_one).mp (hall b hb_lt)
  -- apply the loop characterization with gap = uval n' - 1, start index 0
  set i0 : Std.Usize := UScalar.ofNatCore 0 (by positivity) with hi0def
  have hi0val : Dev.OneBit.uval i0 = 0 := by rw [hi0def, Dev.OneBit.uval_ofNatCore]
  obtain ⟨v, hv, hloop_eq, hveven, hvodd⟩ :=
    Dev.OneBit.loop_char bits n' hn1 hn_small (Dev.OneBit.uval n' - 1) 0 i0
      hi0val (by omega) rfl (fun b _ hb => hbits1 b hb)
  -- the loop result is ok (ofNatCore v hv)
  have hbound : Dev.OneBit.uval (UScalar.ofNatCore v hv) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    rw [Dev.OneBit.uval_ofNatCore]
    have := Dev.OneBit.big_bound
    omega
  have hfn := Dev.OneBit.is_one_bit_character_eq_loop bits
    (UScalar.ofNatCore v hv) hloop_eq hbound
  -- uval of the loop result value is v
  have hvval : Dev.OneBit.uval (UScalar.ofNatCore v hv) = v := Dev.OneBit.uval_ofNatCore hv
  refine ⟨decide ((UScalar.ofNatCore (Dev.OneBit.uval (UScalar.ofNatCore v hv) + 1) hbound : Std.Usize) = n'), hfn, ?_⟩
  -- now reduce the boolean condition
  rw [decide_eq_true_eq]
  -- the equality of Usizes reduces to equality of values
  have hkey : ((UScalar.ofNatCore (Dev.OneBit.uval (UScalar.ofNatCore v hv) + 1) hbound : Std.Usize) = n') ↔
      (Dev.OneBit.uval (UScalar.ofNatCore v hv) + 1 = Dev.OneBit.uval n') := by
    constructor
    · intro h
      have := congrArg Dev.OneBit.uval h
      rwa [Dev.OneBit.uval_ofNatCore] at this
    · intro h
      apply Dev.OneBit.uval_inj
      rw [Dev.OneBit.uval_ofNatCore]; exact h
  rw [hkey, hvval]
  -- relate v to uval n' via parity
  rcases Nat.even_or_odd (Dev.OneBit.uval n' - 1) with hpar | hpar
  · -- gap even: v = uval n' - 1, so v + 1 = uval n'
    have hg : (Dev.OneBit.uval n' - 1) % 2 = 0 := Nat.even_iff.mp hpar
    have hvval : v = Dev.OneBit.uval n' - 1 := hveven hg
    rw [hvval]
    omega
  · -- gap odd: v = uval n', so v + 1 ≠ uval n'
    have hg : (Dev.OneBit.uval n' - 1) % 2 = 1 := Nat.odd_iff.mp hpar
    have hvval : v = Dev.OneBit.uval n' := hvodd hg
    rw [hvval]
    constructor
    · intro h; omega
    · intro h; omega

theorem spec_5_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1)) := by
  sorry

/-- Let s be the slice bits[1..n) (indices 1 through n-1). The value returned by the function on bits equals the value returned by the function on s.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 2 and bits[0] = 0. -/
theorem spec_6 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (h0 : bitAt bits.val 0 = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 1) = ok r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (h0 : bitAt bits.val 0 = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 1) = ok r) := by
  sorry

/-- Let s be the slice bits[2..n) (indices 2 through n-1). The value returned by the function on bits equals the value returned by the function on s.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 3 and bits[0] = 1. -/
theorem spec_7 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 3 ≤ n)
    (h0 : bitAt bits.val 0 = some 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 2) = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 3 ≤ n)
    (h0 : bitAt bits.val 0 = some 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 2) = ok r) := by
  sorry

/-- For each c in {[1,0], [1,1]}, let bits' be the concatenation c ++ bits, so len(bits') = n+2, bits'[0] = 1, bits'[1] = c[1], and bits'[i+2] = bits[i] for 0 <= i < n. The value returned by the function on bits' equals the value returned by the function on bits.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n <= 998. -/
theorem spec_8 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hbound : n ≤ 998) :
    (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 0#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) ∧
      (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 1#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hbound : n ≤ 998), (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 0#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) ∧
      (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 1#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r)) := by
  sorry

/-- Whenever the function returns false, n >= 2, bits[n-2] = 1, and in the unique decomposition of bits into blocks [0], [1,0], [1,1], the final block is the two-bit block [1,0] occupying indices n-2 and n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_9 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = false →
      2 ≤ n ∧ bitAt bits.val (n - 2) = some 1 ∧ EndsWithTwoBitBlock bits.val n := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = false →
      2 ≤ n ∧ bitAt bits.val (n - 2) = some 1 ∧ EndsWithTwoBitBlock bits.val n) := by
  sorry

/-- Whenever the function returns true, in the unique decomposition of bits into blocks [0], [1,0], [1,1], the final block is the one-bit block [0] occupying index n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_10 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = true →
      EndsWithOneBitBlock bits.val n := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = true →
      EndsWithOneBitBlock bits.val n) := by
  sorry

end AegisSpec.IsOneBitCharacter
