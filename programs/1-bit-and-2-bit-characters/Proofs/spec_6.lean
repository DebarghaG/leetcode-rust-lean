import Aegis.IsOneBitCharacter.Code.Funs

/-
Proof of `spec_6` (1-bit-and-2-bit-characters).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsOneBitCharacter.is_one_bit_character`

LeetCode problem `1-bit-and-2-bit-characters`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsOneBitCharacter

open Aeneas.Std in
example : True := by
  trivial

#check @bind_tc_ok

/-- The scalar type `Usize` has at least ten address bits, so `2 ^ numBits ≥ 2^10`
    is a valid lower bound. -/
theorem usize_numBits_ge : 10 ≤ UScalarTy.Usize.numBits := by
  have h : UScalarTy.Usize.numBits = System.Platform.numBits := by simp [UScalarTy]
  rw [h]
  rcases System.Platform.numBits_eq with h | h <;> omega



/-- Native recursive parser index: returns the index at which parsing of `l`
    starting at `a` terminates (where `a + 1 ≥ N`). -/
def parseIdx (l : List Std.I64) (a N : ℕ) : ℕ :=
  if a + 1 < N then
    if l[a]! = (0#i64) then parseIdx l (a + 1) N
    else parseIdx l (a + 2) N
  else a
termination_by N - a
decreasing_by
  · omega
  · omega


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

/-- The function returns true if and only if n is odd.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. For every i with 0 <= i < n-1, bits[i] = 1. -/
theorem spec_5 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1)) := by
  sorry

open Aegis.IsOneBitCharacter in
/-- One-step unfolding of the parsing loop. -/
theorem loop_unfold (bits : Slice Std.I64) (n i : Std.Usize) :
    is_one_bit_character_loop bits n i =
      (is_one_bit_character_loop.body bits n i >>= fun r =>
        match r with
        | ControlFlow.cont x' => is_one_bit_character_loop bits n x'
        | ControlFlow.done x => ok x) := by
  conv_lhs => rw [is_one_bit_character_loop, Aeneas.Std.loop]
  congr 1
  funext r
  match r with
  | ControlFlow.cont x => rfl
  | ControlFlow.done x => rfl

/-- `parseIdx` never exceeds the limit `N`. -/
theorem parseIdx_le (l : List Std.I64) (a N : ℕ) (ha : a ≤ N) : parseIdx l a N ≤ N := by
  have key : ∀ d a N, a ≤ N → N - a ≤ d → parseIdx l a N ≤ N := by
    intro d
    induction d with
    | zero =>
      intro a N ha hd
      unfold parseIdx
      split
      · omega
      · omega
    | succ d ih =>
      intro a N ha hd
      unfold parseIdx
      split
      · rename_i h
        split
        · exact ih (a + 1) N (by omega) (by omega)
        · exact ih (a + 2) N (by omega) (by omega)
      · omega
  exact key (N - a) a N ha le_rfl

/-- Any `Std.Usize` value is below `2 ^ numBits`. -/
theorem Usize_val_lt (i : Std.Usize) : i.val < 2 ^ UScalarTy.Usize.numBits :=
  UScalar.hmax i

/-- In-bounds value of `Slice.index_usize`. -/
theorem index_usize_inbounds (bits : Slice Std.I64) (i : Std.Usize)
    (h : i.val < bits.val.length) :
    Slice.index_usize bits i = ok (bits.val[i.val]) := by
  unfold Slice.index_usize
  have he : bits[i]? = some (bits.val[i.val]) := List.getElem?_eq_getElem h
  exact he ▸ rfl

/-- In-bounds value of `i + k#usize`. -/
theorem Usize_add_lit (i : Std.Usize) (k : ℕ) (hk : k ≤ UScalar.cMax UScalarTy.Usize)
    (h : i.val + k < 2 ^ UScalarTy.Usize.numBits) :
    i + k#usize = ok (UScalar.ofNatCore (i.val + k) h) := by
  show UScalar.add i (Usize.ofNat k hk) = _
  have hv : (k#usize : Std.Usize).val = k := by
    show (UScalar.ofNatCore k _).val = k
    exact UScalar.ofNatCore_val_eq _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [hv]
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + k) = true := by
    show decide (i.val + k < 2 ^ UScalarTy.Usize.numBits) = true
    simpa using h
  simp only [hb, dif_pos]
  rfl

/-- Bound used to build `ofNatCore` for the loop result. -/
theorem parseIdx_bound (bits : Slice Std.I64) (i N : Std.Usize) (hi : i.val ≤ N.val) :
    parseIdx bits.val i.val N.val < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := Usize_val_lt N
  have h2 := parseIdx_le bits.val i.val N.val hi
  omega

open Aegis.IsOneBitCharacter in
/-- The loop computes `parseIdx`. -/
theorem loop_eq (bits : Slice Std.I64) (N : Std.Usize) (hNle : N.val ≤ bits.val.length)
    (hNlt : N.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∀ i : Std.Usize, (hi : i.val ≤ N.val) →
      is_one_bit_character_loop bits N i =
        ok (UScalar.ofNatCore (parseIdx bits.val i.val N.val) (parseIdx_bound bits i N hi)) := by
  intro i hi
  -- strong induction on the measure N.val - i.val
  have key : ∀ d : ℕ, ∀ (i : Std.Usize) (hi : i.val ≤ N.val), N.val - i.val ≤ d →
      is_one_bit_character_loop bits N i =
        ok (UScalar.ofNatCore (parseIdx bits.val i.val N.val) (parseIdx_bound bits i N hi)) := by
    intro d
    induction d with
    | zero =>
      intro i hi hd
      -- N.val ≤ i.val, so loop terminates immediately
      have hiN : i.val = N.val := by omega
      -- bound for i + 1
      have hb1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      have hk1 : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
        decide
      have hadd : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hb1) :=
        Usize_add_lit i 1 hk1 hb1
      -- parseIdx base case
      have hparse : parseIdx bits.val i.val N.val = i.val := by
        unfold parseIdx
        have : ¬ (i.val + 1 < N.val) := by omega
        split <;> simp_all
      -- body evaluates to ok (done i) since i + 1 >= N
      have hcond : ¬ (UScalar.ofNatCore (i.val + 1) hb1 < N) := by
        rw [UScalar.lt_equiv]
        simp only [UScalar.ofNatCore_val_eq]
        omega
      have hbody : is_one_bit_character_loop.body bits N i = ok (ControlFlow.done i) := by
        have h1 : is_one_bit_character_loop.body bits N i
            = ok (ControlFlow.done i) := by
          simp only [is_one_bit_character_loop.body, hadd]
          refine (bind_tc_ok _ _).trans ?_
          rw [if_neg hcond]
        exact h1
      -- unfold loop once
      rw [loop_unfold, hbody]
      have h2 : (ok (ControlFlow.done i) >>= fun r =>
          match r with
          | ControlFlow.cont x' => is_one_bit_character_loop bits N x'
          | ControlFlow.done x => ok x) = ok i := bind_tc_ok _ _
      rw [h2]
      show ok i = _
      congr 1
      exact UScalar.val_eq_imp_iff.mpr (id (Eq.symm hparse))
    | succ d ih =>
      intro i hi hd
      rcases lt_or_eq_of_le hi with hlt | heq
      · -- i.val < N.val : one step
        have hlen : i.val < bits.val.length := lt_of_lt_of_le hlt hNle
        have hb1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := Usize_val_lt N; omega
        have hk1 : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
        have hadd1 : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hb1) :=
          Usize_add_lit i 1 hk1 hb1
        have hb2 : i.val + 2 < 2 ^ UScalarTy.Usize.numBits := by
          have := Usize_val_lt N; have := hNlt; omega
        have hk2 : (2 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
        have hadd2 : i + 2#usize = ok (UScalar.ofNatCore (i.val + 2) hb2) :=
          Usize_add_lit i 2 hk2 hb2
        have hidx : Slice.index_usize bits i = ok (bits.val[i.val]) :=
          index_usize_inbounds bits i hlen
        have hbit! : bits.val[i.val]! = bits.val[i.val] := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
          rfl
        rcases lt_trichotomy (i.val + 1) N.val with hlt1 | heq1 | hgt1
        · -- i.val + 1 < N.val : recurse after one bit
          have hcondN : UScalar.ofNatCore (i.val + 1) hb1 < N := by
            rw [UScalar.lt_equiv]; simp only [UScalar.ofNatCore_val_eq]; omega
          by_cases hbit : bits.val[i.val] = (0#i64)
          · -- bit = 0 : recurse at i+1
            have hbody : is_one_bit_character_loop.body bits N i
                = ok (ControlFlow.cont (UScalar.ofNatCore (i.val + 1) hb1)) := by
              simp only [is_one_bit_character_loop.body, hadd1]
              refine (bind_tc_ok _ _).trans ?_
              rw [if_pos hcondN, hidx]
              refine (bind_tc_ok _ _).trans ?_
              rw [if_pos (by simpa using hbit)]
            rw [loop_unfold, hbody]
            have hrec := ih (UScalar.ofNatCore (i.val + 1) hb1) (by
              rw [UScalar.ofNatCore_val_eq]; omega) (by
              rw [UScalar.ofNatCore_val_eq]; omega)
            have hmatch : (ok (ControlFlow.cont (UScalar.ofNatCore (i.val + 1) hb1)) >>= fun r =>
                match r with
                | ControlFlow.cont x' => is_one_bit_character_loop bits N x'
                | ControlFlow.done x => ok x)
                = is_one_bit_character_loop bits N (UScalar.ofNatCore (i.val + 1) hb1) :=
              bind_tc_ok _ _
            have hp : parseIdx bits.val i.val N.val = parseIdx bits.val (i.val + 1) N.val := by
              conv_lhs => unfold parseIdx
              rw [if_pos (show i.val + 1 < N.val by omega),
                show bits.val[i.val]! = (0#i64) by rw [hbit!]; exact hbit,
                if_pos rfl]
            refine hmatch.trans (hrec.trans ?_)
            congr 1
            apply UScalar.val_eq_imp_iff.mpr
            rw [UScalar.ofNatCore_val_eq]
            exact id (Eq.symm hp)
          · -- bit = 1 : recurse at i+2
            have hbody : is_one_bit_character_loop.body bits N i
                = ok (ControlFlow.cont (UScalar.ofNatCore (i.val + 2) hb2)) := by
              simp only [is_one_bit_character_loop.body, hadd1]
              refine (bind_tc_ok _ _).trans ?_
              rw [if_pos hcondN, hidx]
              refine (bind_tc_ok _ _).trans ?_
              rw [if_neg (by simpa using hbit), hadd2]
              exact bind_tc_ok _ _
            rw [loop_unfold, hbody]
            have hrec := ih (UScalar.ofNatCore (i.val + 2) hb2) (by
              rw [UScalar.ofNatCore_val_eq]; omega) (by
              rw [UScalar.ofNatCore_val_eq]; omega)
            have hmatch : (ok (ControlFlow.cont (UScalar.ofNatCore (i.val + 2) hb2)) >>= fun r =>
                match r with
                | ControlFlow.cont x' => is_one_bit_character_loop bits N x'
                | ControlFlow.done x => ok x)
                = is_one_bit_character_loop bits N (UScalar.ofNatCore (i.val + 2) hb2) :=
              bind_tc_ok _ _
            have hp : parseIdx bits.val i.val N.val = parseIdx bits.val (i.val + 2) N.val := by
              conv_lhs => unfold parseIdx
              rw [if_pos (show i.val + 1 < N.val by omega),
                if_neg (show ¬ (bits.val[i.val]! = (0#i64)) by rw [hbit!]; exact hbit)]
            refine hmatch.trans (hrec.trans ?_)
            congr 1
            apply UScalar.val_eq_imp_iff.mpr
            rw [UScalar.ofNatCore_val_eq]
            exact id (Eq.symm hp)
        · -- i.val + 1 = N.val : terminate (body condition i1 < N is false)
          have hcond : ¬ (UScalar.ofNatCore (i.val + 1) hb1 < N) := by
            rw [UScalar.lt_equiv]; simp only [UScalar.ofNatCore_val_eq]; omega
          have hparse : parseIdx bits.val i.val N.val = i.val := by
            unfold parseIdx
            have : ¬ (i.val + 1 < N.val) := by omega
            split <;> simp_all
          have hbody : is_one_bit_character_loop.body bits N i = ok (ControlFlow.done i) := by
            simp only [is_one_bit_character_loop.body, hadd1]
            refine (bind_tc_ok _ _).trans ?_
            rw [if_neg hcond]
          rw [loop_unfold, hbody]
          have h2 : (ok (ControlFlow.done i) >>= fun r =>
              match r with
              | ControlFlow.cont x' => is_one_bit_character_loop bits N x'
              | ControlFlow.done x => ok x) = ok i := bind_tc_ok _ _
          rw [h2]
          show ok i = _
          congr 1
          exact UScalar.val_eq_imp_iff.mpr (id (Eq.symm hparse))
        · omega
      · -- i.val = N.val : terminate
        have hb1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have := Usize_val_lt N; omega
        have hk1 : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
        have hadd : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hb1) :=
          Usize_add_lit i 1 hk1 hb1
        have hparse : parseIdx bits.val i.val N.val = i.val := by
          unfold parseIdx
          have : ¬ (i.val + 1 < N.val) := by omega
          split <;> simp_all
        have hcond : ¬ (UScalar.ofNatCore (i.val + 1) hb1 < N) := by
          rw [UScalar.lt_equiv]
          simp only [UScalar.ofNatCore_val_eq]
          omega
        have hbody : is_one_bit_character_loop.body bits N i = ok (ControlFlow.done i) := by
          have h1 : is_one_bit_character_loop.body bits N i
              = ok (ControlFlow.done i) := by
            simp only [is_one_bit_character_loop.body, hadd]
            refine (bind_tc_ok _ _).trans ?_
            rw [if_neg hcond]
          exact h1
        rw [loop_unfold, hbody]
        have h2 : (ok (ControlFlow.done i) >>= fun r =>
            match r with
            | ControlFlow.cont x' => is_one_bit_character_loop bits N x'
            | ControlFlow.done x => ok x) = ok i := bind_tc_ok _ _
        rw [h2]
        show ok i = _
        congr 1
        exact UScalar.val_eq_imp_iff.mpr (id (Eq.symm hparse))
  exact key (N.val - i.val) i hi le_rfl

open Aegis.IsOneBitCharacter in
/-- Reduction of `is_one_bit_character` when the loop at offset `0` computes
    `parseIdx`. -/
theorem is_one_bit_character_eq (bits : Slice Std.I64)
    (hMlt : (Slice.len bits).val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    Aegis.IsOneBitCharacter.is_one_bit_character bits =
      ok (decide (parseIdx bits.val 0 (Slice.len bits).val + 1
        = (Slice.len bits).val)) := by
  unfold is_one_bit_character
  set M := Slice.len bits with hM
  have hMle : M.val ≤ bits.val.length := le_of_eq (by rw [hM]; rfl)
  have hloop := loop_eq bits M hMle hMlt 0#usize (Nat.zero_le _)
  show (is_one_bit_character_loop bits M 0#usize >>= fun i =>
      (i + 1#usize >>= fun i1 => ok (decide (i1 = M)))) = _
  rw [hloop, bind_tc_ok]
  -- normalize (0#usize).val to 0 so the parseIdx index matches
  have h0val : ((0 : ℕ)#usize).val = 0 := by
    show (UScalar.ofNatCore 0 _).val = 0
    exact UScalar.ofNatCore_val_eq _
  simp only [h0val]
  -- now : ok (ofNatCore (parseIdx bits.val 0 M.val) _) + 1#usize >>= fun i1 => ok (decide (i1 = M))
  have hx : parseIdx bits.val 0 M.val < 2 ^ UScalarTy.Usize.numBits := by
    have := Usize_val_lt M; have := parseIdx_le bits.val 0 M.val (Nat.zero_le _); omega
  have hk1 : (1 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by decide
  have hb1 : (UScalar.ofNatCore (parseIdx bits.val 0 M.val) hx).val + 1
      < 2 ^ UScalarTy.Usize.numBits := by
    have := hMlt; have := parseIdx_le bits.val 0 M.val (Nat.zero_le _);
    simp only [UScalar.ofNatCore_val_eq]; omega
  have hadd := Usize_add_lit (UScalar.ofNatCore (parseIdx bits.val 0 M.val) hx) 1 hk1 hb1
  rw [hadd, bind_tc_ok]
  congr 1
  have hv : (UScalar.ofNatCore ((UScalar.ofNatCore (parseIdx bits.val 0 M.val) hx).val + 1)
      hb1).val = parseIdx bits.val 0 M.val + 1 := by
    simp only [UScalar.ofNatCore_val_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg UScalar.val h
    rw [hv] at this
    exact this
  · intro h
    apply UScalar.val_eq_imp_iff.mpr
    rw [hv]; exact h

/-- `(l.drop a)[0]! = l[a]!` when `a < l.length`. -/
theorem drop_getElem! (l : List Std.I64) (a : ℕ) (h : a < l.length) :
    (l.drop a)[0]! = l[a]! := by
  have h0 : 0 < (l.drop a).length := by
    rw [List.length_drop]; omega
  have hd : (l.drop a)[0] = l[a] := by
    rw [List.getElem_drop]; simp
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0, hd,
    Option.getD_some]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- If the first bit of `m` is `0` and `1 < M`, parsing from offset `0` is the
    same as parsing from offset `1`. -/
theorem parseIdx_step_zero (m : List Std.I64) (M : ℕ) (hM : 1 < M)
    (hb : m[0]! = (0#i64)) :
    parseIdx m 0 M = parseIdx m 1 M := by
  have h1 : (0 : ℕ) + 1 < M := by omega
  conv_lhs => unfold parseIdx
  rw [if_pos h1, if_pos hb]

/-- Reindexing lemma: parsing from offset `a` on `l` corresponds to parsing
    from offset `0` on `l.drop a`, shifted by `a`. -/
theorem parseIdx_drop :
    ∀ d, ∀ (l : List Std.I64) a N, a ≤ N → N - a ≤ d → N ≤ l.length →
      parseIdx l a N = parseIdx (l.drop a) 0 (N - a) + a := by
  intro d
  induction d with
  | zero =>
    intro l a N ha hd hlen
    have haN : a = N := by omega
    have e1 : parseIdx l a N = a := by
      unfold parseIdx; rw [if_neg (by omega)]
    have e2 : parseIdx (l.drop a) 0 (N - a) = 0 := by
      unfold parseIdx; rw [if_neg (by omega)]
    rw [e1, e2]; omega
  | succ d ih =>
    intro l a N ha hd hlen
    rcases eq_or_lt_of_le ha with heq | hlt
    · have haN : a = N := heq
      have e1 : parseIdx l a N = a := by
        unfold parseIdx; rw [if_neg (by omega)]
      have e2 : parseIdx (l.drop a) 0 (N - a) = 0 := by
        unfold parseIdx; rw [if_neg (by omega)]
      rw [e1, e2]; omega
    · have hlen0 : a < l.length := lt_of_lt_of_le hlt hlen
      have hbit : (l.drop a)[0]! = l[a]! := drop_getElem! l a hlen0
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq1 | hlt1
      · unfold parseIdx
        have hg : ¬ (a + 1 < N) := by omega
        rw [if_neg hg]
        have hg2 : ¬ (0 + 1 < N - a) := by omega
        rw [if_neg hg2]
        omega
      · conv_lhs => unfold parseIdx
        rw [if_pos hlt1]
        by_cases hbit0 : l[a]! = (0#i64)
        · rw [if_pos hbit0]
          have ihL : parseIdx l (a + 1) N
              = parseIdx (l.drop (a + 1)) 0 (N - (a + 1)) + (a + 1) :=
            ih l (a + 1) N (by omega) (by omega) hlen
          have hM : 1 < N - a := by omega
          have hm_len : N - a ≤ (l.drop a).length := by
            rw [List.length_drop]; omega
          have hm_bit : (l.drop a)[0]! = (0#i64) := by rw [hbit, hbit0]
          have ihD : parseIdx (l.drop a) 0 (N - a)
              = parseIdx ((l.drop a).drop 1) 0 ((N - a) - 1) + 1 := by
            have hstep : parseIdx (l.drop a) 0 (N - a)
                = parseIdx (l.drop a) 1 (N - a) :=
              parseIdx_step_zero (l.drop a) (N - a) hM hm_bit
            have hrec := ih (l.drop a) 1 (N - a) (by omega) (by omega) hm_len
            rw [hstep, hrec]
          have hdropdrop : (l.drop a).drop 1 = l.drop (a + 1) := by
            rw [List.drop_drop]
          have hNa : (N - a) - 1 = N - (a + 1) := by omega
          rw [ihL, ihD, hdropdrop, hNa]
          omega
        · rw [if_neg hbit0]
          have hlt2 : a + 2 ≤ N := by omega
          have ihL : parseIdx l (a + 2) N
              = parseIdx (l.drop (a + 2)) 0 (N - (a + 2)) + (a + 2) :=
            ih l (a + 2) N (by omega) (by omega) hlen
          have hM : 1 < N - a := by omega
          have hm_len : N - a ≤ (l.drop a).length := by
            rw [List.length_drop]; omega
          have hm_bit : (l.drop a)[0]! ≠ (0#i64) := by rw [hbit]; exact hbit0
          have ihD : parseIdx (l.drop a) 0 (N - a)
              = parseIdx ((l.drop a).drop 2) 0 ((N - a) - 2) + 2 := by
            have hstep : parseIdx (l.drop a) 0 (N - a)
                = parseIdx (l.drop a) 2 (N - a) := by
              have h1 : (0 : ℕ) + 1 < N - a := by omega
              conv_lhs => unfold parseIdx
              rw [if_pos h1, if_neg hm_bit]
            have hrec := ih (l.drop a) 2 (N - a) (by omega) (by omega) hm_len
            rw [hstep, hrec]
          have hdropdrop : (l.drop a).drop 2 = l.drop (a + 2) := by
            rw [List.drop_drop]
          have hNa : (N - a) - 2 = N - (a + 2) := by omega
          rw [ihL, ihD, hdropdrop, hNa]
          omega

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
  -- abbreviations
  have hNval : (Slice.len bits).val = n := by
    show bits.val.length = n; rw [hlen]
  -- power bound : n + 1 < 2 ^ numBits
  have hpow : (1002 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
    have := usize_numBits_ge; calc (1002 : ℕ) ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) this
  -- bits side hMlt
  have hMltBits : (Slice.len bits).val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    rw [hNval]; omega
  
  -- first bit is 0
  have hbit0 : bits.val[0]! = (0#i64) := by
    have hq : bits.val[0]? = some (0#i64) := by
      have hh := h0
      unfold bitAt at hh
      rcases hcase : bits.val[0]? with _ | v
      · rw [hcase] at hh; simp at hh
      · rw [hcase, Option.map_some] at hh
        have hval : v.val = (0#i64).val := by
          have := Option.some.inj hh
          simpa using this
        have hveq : v = (0#i64) := IScalar.val_eq_imp v (0#i64) hval
        rw [hveq]
    rw [List.getElem!_eq_getElem?_getD, hq, Option.getD_some]
  -- parseIdx relation on bits : from 0 to 1
  have hstep0 : parseIdx bits.val 0 n = parseIdx bits.val 1 n := by
    have h1 : (0 : ℕ) + 1 < n := by omega
    conv_lhs => unfold parseIdx
    rw [if_pos h1, if_pos hbit0]
  -- drop reindex : parseIdx bits.val 1 n = Q + 1 where Q on drop 1
  set Q := parseIdx (bits.val.drop 1) 0 (n - 1) with hQ
  have hdrop : parseIdx bits.val 1 n = Q + 1 := by
    have := parseIdx_drop n bits.val 1 n (by omega) (by omega) (by rw [hlen])
    rw [this]
  -- bits result
  have hbits_eq := is_one_bit_character_eq bits hMltBits
  rw [hNval] at hbits_eq
  -- dropSlice slice
  set s := dropSlice bits 1 with hs
  have hsval : s.val = bits.val.drop 1 := by rw [hs, dropSlice_val]
  have hN'val : (Slice.len s).val = n - 1 := by
    show s.val.length = n - 1; rw [hsval, List.length_drop, hlen]
  have hMltS : (Slice.len s).val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    rw [hN'val]; omega
  have hs_eq := is_one_bit_character_eq s hMltS
  rw [hN'val] at hs_eq
  -- combine : bits = ok (decide (Q+2 = n)), s = ok (decide (Q+1 = n-1))
  refine ⟨decide (Q + 2 = n), ?_, ?_⟩
  · rw [hbits_eq, hstep0, hdrop]
  · rw [hs_eq, hsval]
    congr 1
    congr 1
    apply propext
    constructor <;> intro h <;> omega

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
