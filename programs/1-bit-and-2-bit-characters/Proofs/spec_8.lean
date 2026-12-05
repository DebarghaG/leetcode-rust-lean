import Aegis.IsOneBitCharacter.Code.Funs

/-
Proof of `spec_8` (1-bit-and-2-bit-characters).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsOneBitCharacter.Code.Spec8Helpers

-- Helper lemmas for spec_8
open Aeneas Aeneas.Std Result ControlFlow

namespace Dev.Spec8

/-- Pure walk on bits (length `N`) starting at index `i`, returning the final
index reached. -/
def walkBits (L : List Std.I64) (N : ℕ) (i : ℕ) : ℕ :=
      if i + 1 < N then
        if L.getD i (0#i64) = 0#i64 then walkBits L N (i + 1) else walkBits L N (i + 2)
      else i
  termination_by N - i
  decreasing_by
    · rename_i h; omega
    · rename_i h; omega

@[simp] theorem walkBits_eq (L : List Std.I64) (N i : ℕ) :
    walkBits L N i =
      if i + 1 < N then
        if L.getD i (0#i64) = 0#i64 then walkBits L N (i + 1) else walkBits L N (i + 2)
      else i := by
  rw [walkBits]

theorem getD_cons_succ_succ (x y : Std.I64) (L : List Std.I64) (i : ℕ) :
    (x :: y :: L).getD (i + 2) (0#i64) = L.getD i (0#i64) := by
  cases L with
  | nil => simp [List.getD]
  | cons z L' => simp [List.getD]

/-- The key relation: the walk on `x :: y :: bits` (length `N+2`) starting at
index `i+2` reaches the final index that is `2` more than the walk on `bits`
(length `N`) starting at `i`. -/
theorem walkBits_cons_succ_succ (x y : Std.I64) (L : List Std.I64) (N : ℕ) :
    ∀ m i, N - i = m → walkBits (x :: y :: L) (N + 2) (i + 2) = walkBits L N i + 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hcons : walkBits (x :: y :: L) (N + 2) (i + 2) =
        if (i + 2) + 1 < N + 2 then
          if (x :: y :: L).getD (i + 2) (0#i64) = 0#i64 then
            walkBits (x :: y :: L) (N + 2) ((i + 2) + 1) else walkBits (x :: y :: L) (N + 2) ((i + 2) + 2)
        else (i + 2) := walkBits_eq _ _ _
    have hL : walkBits L N i =
        if i + 1 < N then
          if L.getD i (0#i64) = 0#i64 then walkBits L N (i + 1) else walkBits L N (i + 2)
        else i := walkBits_eq _ _ _
    rw [hcons, hL]
    by_cases hN : i + 1 < N
    · -- stepping case
      rw [if_pos (by omega : (i + 2) + 1 < N + 2), if_pos hN]
      simp only [getD_cons_succ_succ]
      by_cases hb : L.getD i (0#i64) = 0#i64
      · rw [if_pos hb, if_pos hb]
        have := ih (N - (i + 1)) (by omega) (i + 1) rfl
        omega
      · rw [if_neg hb, if_neg hb]
        have := ih (N - (i + 2)) (by omega) (i + 2) rfl
        omega
    · -- termination case
      rw [if_neg hN, if_neg (by omega : ¬ (i + 2) + 1 < N + 2)]

/-- Starting the walk on `x :: y :: bits` (length `N+2`) at index `0`, when
`x ≠ 0`, jumps to index `2`, then continues as `walkBits bits N 0 + 2`. -/
theorem walkBits_cons_head_one (x y : Std.I64) (L : List Std.I64) (N : ℕ)
    (hx : x ≠ 0#i64) (hN : 1 ≤ N) :
    walkBits (x :: y :: L) (N + 2) 0 = walkBits L N 0 + 2 := by
  have h0 : walkBits (x :: y :: L) (N + 2) 0 =
      if (0 : ℕ) + 1 < N + 2 then
        if (x :: y :: L).getD 0 (0#i64) = 0#i64 then
          walkBits (x :: y :: L) (N + 2) (0 + 1)
        else walkBits (x :: y :: L) (N + 2) (0 + 2)
      else 0 := walkBits_eq _ _ _
  rw [h0, if_pos (by omega : (0:ℕ) + 1 < N + 2)]
  have hgetD : (x :: y :: L).getD 0 (0#i64) = x := List.getD_cons_zero
  rw [hgetD, if_neg hx]
  -- now walkBits (x::y::L) (N+2) (0+2) = walkBits L N 0 + 2
  exact walkBits_cons_succ_succ x y L N (N - 0) 0 rfl

/-- The walk on `1 :: y :: L` (length `|L|+2`) at index `0` reaches `walkBits L
|L| 0 + 2`. -/
theorem walkBits_cons_one (y : Std.I64) (L : List Std.I64) (hN : 1 ≤ L.length) :
    walkBits ((1#i64) :: y :: L) (L.length + 2) 0 = walkBits L L.length 0 + 2 :=
  walkBits_cons_head_one (1#i64) y L L.length (by decide) hN

/-! ### Arithmetic helpers -/

theorem numBits_ge_ten : 10 ≤ UScalarTy.Usize.numBits := by
  show 10 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem two_pow_numBits_big : (1001 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h : (10:ℕ) ≤ UScalarTy.Usize.numBits := numBits_ge_ten
  calc (1001:ℕ) < 2^10 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h

theorem tryMk_ofNatCore_ok {x : ℕ} (h : x < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize x = ok (UScalar.ofNatCore x h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, h, decide_true]
  rfl

theorem one_lt_two_pow_numBits : (1 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h := numBits_ge_ten
  have hb : (2:ℕ)^1 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [pow_one] at hb
  omega

theorem two_lt_two_pow_numBits : (2 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
  have h := numBits_ge_ten
  have hb : (2:ℕ)^2 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [pow_two] at hb
  omega

theorem add_one_eq (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) (by simpa using h)) := by
  show UScalar.add i (UScalar.ofNatCore 1 (by have := one_lt_two_pow_numBits; omega)) = _
  unfold UScalar.add
  show UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  exact tryMk_ofNatCore_ok h

theorem add_two_eq (i : Std.Usize) (h : i.val + 2 < 2 ^ UScalarTy.Usize.numBits) :
    i + 2#usize = ok (UScalar.ofNatCore (i.val + 2) (by simpa using h)) := by
  show UScalar.add i (UScalar.ofNatCore 2 (by have := two_lt_two_pow_numBits; omega)) = _
  unfold UScalar.add
  show UScalar.tryMk UScalarTy.Usize (i.val + 2) = _
  exact tryMk_ofNatCore_ok h

/-- The walk never passes index `N`. -/
theorem walkBits_le_aux (L : List Std.I64) (N : ℕ) :
    ∀ m i, N - i = m → i ≤ N → walkBits L N i ≤ N := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm hiN
    unfold walkBits
    split_ifs with h1 h2
    · exact ih (N - (i + 1)) (by omega) (i + 1) rfl (by omega)
    · exact ih (N - (i + 2)) (by omega) (i + 2) rfl (by omega)
    · exact hiN

theorem walkBits_le (L : List Std.I64) (N : ℕ) (i : ℕ) (hi : i ≤ N) :
    walkBits L N i ≤ N :=
  walkBits_le_aux L N (N - i) i rfl hi

/-- The loop body one-step equation. -/
theorem loop_step (bits : Slice Std.I64) (n i : Std.Usize) :
    Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n i =
      (Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i) >>=
        (fun r => match r with
          | cont y => Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n y
          | done y => ok y) := by
  show Aeneas.Std.loop
      (fun i1 => Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i1) i = _
  unfold Aeneas.Std.loop Aegis.IsOneBitCharacter.is_one_bit_character_loop
  congr 1
  funext r
  cases r <;> rfl

theorem body_eq (bits : Slice Std.I64) (n i : Std.Usize) :
    Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i =
      (i + 1#usize) >>= fun i1 =>
        if i1 < n then
          (Slice.index_usize bits i) >>= fun i2 =>
            if i2 = (0#i64) then ok (cont i1)
            else ((i + 2#usize) >>= fun i3 => ok (cont i3))
        else ok (done i) := by
  unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
  rfl

/-- `Slice.len bits` has value equal to the length of the underlying list. -/
theorem sliceLen_val (bits : Slice Std.I64) :
    (Slice.len bits).val = bits.val.length := rfl

/-- The value of `ofNatCore x h` is `x`. -/
theorem ofNatCore_val (x : ℕ) (h : x < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore (ty := UScalarTy.Usize) x h).val = x := rfl

/-- Characterization of the loop in terms of the pure walk, valid as long as
the start index is in range and the length is small (so no arithmetic
overflow occurs). -/
theorem loop_eq_walkBits (bits : Slice Std.I64) (N : ℕ) (hN : bits.val.length = N)
    (hNsmall : N ≤ 1000) :
    ∀ (m : ℕ) (i : Std.Usize), N - i.val = m → (hi : i.val ≤ N) →
      Aegis.IsOneBitCharacter.is_one_bit_character_loop bits (Slice.len bits) i =
        ok (UScalar.ofNatCore (walkBits bits.val N i.val)
            (by have := walkBits_le bits.val N i.val hi; have := two_pow_numBits_big; omega)) := by
  have hbig := two_pow_numBits_big
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm hi
    have hlen : (Slice.len bits).val = N := by rw [sliceLen_val bits, hN]
    rw [loop_step, body_eq]
    -- the +1 addition always succeeds
    have h1 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    rw [add_one_eq i h1]
    -- now bind on i1 = ofNatCore (i.val+1)
    simp only [bind_tc_ok]
    by_cases hcase : (i.val + 1) < N
    · -- stepping case: i1 < n
      rw [if_pos (by rw [UScalar.lt_equiv, sliceLen_val, hN]; exact hcase)]
      -- read bit at index i
      have hiv : i.val < N := by omega
      have hivb : i.val < bits.val.length := by rw [hN]; exact hiv
      have hidx : Slice.index_usize bits i = ok (bits.val[i.val]) := by
        unfold Aeneas.Std.Slice.index_usize
        rw [show bits[i]? = bits.val[i.val]? from rfl, List.getElem?_eq_getElem hivb]
      rw [hidx]
      simp only [bind_tc_ok]
      -- check bit value
      by_cases hb : bits.val.getD i (0#i64) = 0#i64
      · -- bit = 0, step +1
        have hbitval : bits.val[i.val] = (0#i64) := by
          have := List.getD_eq_getElem bits.val (0#i64) hivb
          rw [hb] at this
          simpa using this.symm
        rw [if_pos (by simpa using hbitval)]
        simp only [bind_tc_ok]
        -- result: loop at i1
        have hi1le : (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) (by simpa using h1)).val ≤ N := by
          rw [ofNatCore_val]; omega
        have hrec := ih (N - (i.val + 1)) (by omega)
          (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 1) (by simpa using h1)) rfl hi1le
        rw [hrec]
        -- walkBits at i: i+1<N, getD = 0  ⟹  walkBits i = walkBits (i+1)
        have hw : walkBits bits.val N i.val = walkBits bits.val N (i.val + 1) := by
          rw [walkBits_eq, if_pos (by omega : i.val + 1 < N), if_pos hb]
        exact congrArg ok (by congr 1; exact hw.symm)
      · -- bit ≠ 0, step +2
        have hbitval : bits.val[i.val] ≠ (0#i64) := by
          intro hc
          apply hb
          have := List.getD_eq_getElem bits.val (0#i64) hivb
          rw [this]; exact hc
        rw [if_neg (by simpa using hbitval)]
        -- result: loop at i3 = ofNatCore (i.val+2)
        have h2 : i.val + 2 < 2 ^ UScalarTy.Usize.numBits := by omega
        rw [add_two_eq i h2]
        simp only [bind_tc_ok]
        have hi3le : (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 2) (by simpa using h2)).val ≤ N := by
          rw [ofNatCore_val]; omega
        have hrec3 := ih (N - (i.val + 2)) (by omega)
          (UScalar.ofNatCore (ty := UScalarTy.Usize) (i.val + 2) (by simpa using h2)) rfl hi3le
        rw [hrec3]
        have hw : walkBits bits.val N i.val = walkBits bits.val N (i.val + 2) := by
          rw [walkBits_eq, if_pos (by omega : i.val + 1 < N), if_neg hb]
        exact congrArg ok (by congr 1; exact hw.symm)
    · -- termination case: i.val + 1 ≥ N, so i.val = N - 1
      rw [if_neg (by rw [UScalar.lt_equiv, sliceLen_val, hN, ofNatCore_val]; omega)]
      simp only [bind_tc_ok]
      -- walkBits at i: i+1 < N false
      have hw : walkBits bits.val N i.val = i.val := by
        rw [walkBits_eq, if_neg (by omega : ¬ i.val + 1 < N)]
      congr 1
      apply UScalar.val_eq_imp_iff.mpr
      show i.val = (UScalar.ofNatCore (walkBits bits.val N i.val) _).val
      rw [ofNatCore_val]
      exact hw.symm

/-- Deciding equality of scalars equals deciding equality of their values. -/
theorem decide_uscalar_eq (a b : Std.Usize) :
    decide (a = b) = decide (a.val = b.val) := by
  simp only [UScalar.val_eq_imp_iff]

/-- Adding one to `ofNatCore w h` as a scalar result. -/
theorem ofNatCore_add_one (w : ℕ) (h : w + 1 < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.ofNatCore (ty := UScalarTy.Usize) w (by omega) + 1#usize =
      ok (UScalar.ofNatCore (ty := UScalarTy.Usize) (w + 1) (by simpa using h)) := by
  show UScalar.add (UScalar.ofNatCore (ty := UScalarTy.Usize) w (by omega))
      (UScalar.ofNatCore 1 _) = _
  unfold UScalar.add
  show UScalar.tryMk UScalarTy.Usize (w + 1) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, h, decide_true]
  rfl

/-- Characterization of the whole function in terms of the pure walk
starting at index `0`. -/
theorem is_one_bit_character_eq (bits : Slice Std.I64) (N : ℕ) (hN : bits.val.length = N)
    (hNsmall : N ≤ 1000) :
    Aegis.IsOneBitCharacter.is_one_bit_character bits =
      ok (decide (walkBits bits.val N 0 + 1 = N)) := by
  have hbig := two_pow_numBits_big
  have hlen : (Slice.len bits).val = N := by rw [sliceLen_val bits, hN]
  have hzero : (0#usize : Std.Usize).val = 0 := rfl
  unfold Aegis.IsOneBitCharacter.is_one_bit_character
  simp only []
  -- loop at index 0
  have hloop := loop_eq_walkBits bits N hN hNsmall (N - (0#usize : Std.Usize).val)
    (0#usize : Std.Usize) rfl (by simp)
  rw [hloop]
  have hwle : walkBits bits.val N 0 ≤ N := walkBits_le bits.val N 0 (by omega)
  have hwbig : walkBits bits.val N 0 + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have := two_pow_numBits_big; omega
  -- convert the do-block to explicit `>>=` form, then reduce binds
  show (ok (UScalar.ofNatCore (ty := UScalarTy.Usize) (walkBits bits.val N 0) (by
        have := walkBits_le bits.val N 0 (by omega : (0:ℕ) ≤ N);
        have := two_pow_numBits_big; omega)) >>= fun i =>
        (i + 1#usize) >>= fun i1 => ok (decide (i1 = Slice.len bits))) = _
  simp only [bind_tc_ok]
  -- now: (ofNatCore w + 1) >>= fun i1 => ok (decide (i1 = len))
  rw [ofNatCore_add_one (walkBits bits.val N 0) hwbig]
  simp only [bind_tc_ok]
  -- now: ok (decide (ofNatCore (w+1) _ = len)) = ok (decide (w + 1 = N))
  congr 1
  simp only [UScalar.val_eq_imp_iff]
  show decide ((walkBits bits.val N 0 + 1) = bits.val.length) = decide (walkBits bits.val N 0 + 1 = N)
  rw [hN]

end Dev.Spec8

end -- Aegis.IsOneBitCharacter.Code.Spec8Helpers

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
  -- the value returned by the function on bits
  set r : Bool := decide (Dev.Spec8.walkBits bits.val n 0 + 1 = n) with hr
  have hb : Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r := by
    have h := Dev.Spec8.is_one_bit_character_eq bits n hlen (by omega)
    rw [hr]; exact h
  -- a helper for both consSlice cases
  have key : ∀ c : Std.I64,
      Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 c bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r := by
    intro c
    have hcv : (consSlice 1#i64 c bits (by
        have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
        omega)).val = (1#i64) :: c :: bits.val := consSlice_val _ _ _ _
    have hlen' : (consSlice 1#i64 c bits (by
        have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
        omega)).val.length = n + 2 := by
      rw [hcv, List.length_cons, List.length_cons, hlen]
    have hsmall : n + 2 ≤ 1000 := by omega
    have hres := Dev.Spec8.is_one_bit_character_eq
      (consSlice 1#i64 c bits (by
        have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
        omega)) (n + 2) hlen' hsmall
    -- rewrite the walk on the cons slice
    have hhead : (consSlice 1#i64 c bits (by
        have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
        omega)).val.length = bits.val.length + 2 := by
      rw [hcv, List.length_cons, List.length_cons, hlen]
    have hw : Dev.Spec8.walkBits (consSlice 1#i64 c bits (by
        have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
        omega)).val (n + 2) 0 = Dev.Spec8.walkBits bits.val n 0 + 2 := by
      rw [hcv]
      have := Dev.Spec8.walkBits_cons_one c bits.val (by omega)
      rw [hlen] at this
      exact this
    rw [hw] at hres
    -- decide (walkBits bits.val n 0 + 2 + 1 = n + 2) = decide (walkBits bits.val n 0 + 1 = n)
    have hdec : decide (Dev.Spec8.walkBits bits.val n 0 + 2 + 1 = n + 2) = r := by
      rw [hr, decide_eq_decide]; omega
    rw [hdec] at hres
    exact hres
  exact ⟨⟨r, hb, key 0#i64⟩, ⟨r, hb, key 1#i64⟩⟩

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
