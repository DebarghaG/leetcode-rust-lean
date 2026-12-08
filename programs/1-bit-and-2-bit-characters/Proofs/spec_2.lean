import Aegis.IsOneBitCharacter.Code.Funs

/-
Proof of `spec_2` (1-bit-and-2-bit-characters).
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



/-- Adding two `Usize` values that stay below the modulus bound returns `ok`. -/
theorem uscalar_add_eq_ok (x c : Std.Usize)
    (h : x.val + c.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ z, (x + c : Result Std.Usize) = ok z ∧ z.val = x.val + c.val := by
  refine ⟨UScalar.ofNatCore (x.val + c.val) ?_, ?_, ?_⟩
  · exact h
  · show Aeneas.Std.UScalar.add x c = ok _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.UScalar.check_bounds
    rw [dif_pos (by simp only [decide_eq_true_eq]; exact h)]
    rfl
  · rfl

/-- For an in-bounds index, `index_usize` returns `ok` of the element. -/
theorem index_usize_eq_ok (bits : Slice Std.I64) (i : Std.Usize)
    (h : i.val < bits.val.length) :
    ∃ z, Slice.index_usize bits i = ok z := by
  refine ⟨((↑bits : List Std.I64)[(↑i : ℕ)]), ?_⟩
  rw [Slice.index_usize.eq_def]
  rw [GetElem?.getElem?]
  unfold instGetElem?SliceUsizeLtNatValLengthVal
  have hval : ((↑bits : List Std.I64)[(↑i : ℕ)]?) = some ((↑bits : List Std.I64)[(↑i : ℕ)]) :=
    List.getElem?_eq_getElem h
  simp only [hval]

/-- The loop body always returns `ok` of a control-flow value, provided the
  starting index `i` is small enough that `i + 2` does not overflow. -/
theorem is_one_bit_character_loop_body_eq_ok
    (bits : Slice Std.I64) (n i : Std.Usize) (hbi : i.val + 2 < 2 ^ UScalarTy.Usize.numBits)
    (hn : n.val = bits.val.length) :
    ∃ b, Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i = ok b := by
  unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
  obtain ⟨i1, hi1, hi1v⟩ := uscalar_add_eq_ok i (1#usize) (by
    have hb : (1#usize : Std.Usize).val = 1 := by rfl
    rw [hb]
    have := System.Platform.le_numBits
    have : (1 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := Nat.one_le_two_pow
    omega)
  obtain ⟨i3, hi3, _⟩ := uscalar_add_eq_ok i (2#usize) (by
    have hb : (2#usize : Std.Usize).val = 2 := by rfl
    rw [hb]
    have := System.Platform.le_numBits
    omega)
  rw [hi1, hi3, Std.pure_bind]
  by_cases hlt : (i1 < n)
  · rw [if_pos hlt]
    have hltv : i1.val < n.val := hlt
    obtain ⟨i2, hi2⟩ := index_usize_eq_ok bits i (by
      -- i.val + 1 = i1.val < n.val = bits.val.length
      rw [← hn]; omega)
    rw [hi2, Std.pure_bind]
    by_cases hz : (i2 = 0#i64)
    · rw [if_pos hz]; exact ⟨ControlFlow.cont i1, rfl⟩
    · rw [if_neg hz, Std.pure_bind]; exact ⟨ControlFlow.cont i3, rfl⟩
  · rw [if_neg hlt]; exact ⟨ControlFlow.done i, rfl⟩

/-- When `i ≥ n`, the body terminates immediately with `done i`. -/
theorem is_one_bit_character_loop_body_eq_done
    (bits : Slice Std.I64) (n i : Std.Usize) (hbi : i.val + 2 < 2 ^ UScalarTy.Usize.numBits)
    (hn : n.val ≤ i.val) :
    Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i = ok (ControlFlow.done i) := by
  unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
  obtain ⟨i1, hi1, hi1v⟩ := uscalar_add_eq_ok i (1#usize) (by
    have hb : (1#usize : Std.Usize).val = 1 := by rfl
    rw [hb]; have := System.Platform.le_numBits; omega)
  rw [hi1, Std.pure_bind]
  have hi1n : ¬ (i1 < n) := by
    have : i1.val = i.val + 1 := by
      have hb : (1#usize : Std.Usize).val = 1 := by rfl
      omega
    intro hc; have hcv : i1.val < n.val := hc
    omega
  rw [if_neg hi1n]

/-- The monotonicity of the loop functional. -/
theorem is_one_bit_character_loop_mono (bits : Slice Std.I64) (n : Std.Usize) :
    Lean.Order.monotone
      (fun (f : (x : Std.Usize) → Aeneas.Std.Result Std.Usize) =>
        fun (i : Std.Usize) =>
          Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i >>=
            (fun r => match r with
              | ControlFlow.cont x => f x
              | ControlFlow.done x => ok x)) := by
  intro f g hfg
  intro i
  show @Lean.Order.PartialOrder.rel.{1} (Aeneas.Std.Result Std.Usize)
      (@Aeneas.Std.instPartialOrderResult.{0} Std.Usize)
      (Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i >>=
        (fun r => match r with
          | ControlFlow.cont x => f x | ControlFlow.done x => ok x))
      (Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i >>=
        (fun r => match r with
          | ControlFlow.cont x => g x | ControlFlow.done x => ok x))
  apply Lean.Order.MonoBind.bind_mono_right
  intro r
  cases r with
  | cont x => exact hfg x
  | done x => exact Lean.Order.PartialOrder.rel_refl

/-- The unfolding equation for the loop. -/
theorem loop_eq (bits : Slice Std.I64) (n i : Std.Usize) :
    Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n i =
      Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i >>=
        (fun r => match r with
          | ControlFlow.cont x => Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n x
          | ControlFlow.done x => ok x) := by
  have hstep : ∀ x : Std.Usize,
      Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n x =
        Aeneas.Std.loop (fun i1 => Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i1) x :=
    fun _ => rfl
  show Aeneas.Std.loop (fun i1 => Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i1) i = _
  unfold Aeneas.Std.loop
  congr 1
  funext r
  cases r with
  | cont x => exact (hstep x).symm
  | done x => rfl

/-- The loop never fails: for every starting index it returns `ok` of some value.
  Proved by strong induction on the measure `n - i`. -/
theorem is_one_bit_character_loop_returns_ok
    (bits : Slice Std.I64) (n : Std.Usize) (hn : n.val ≤ 1000)
    (hlen : n.val = bits.val.length) :
    ∀ (k : ℕ) (i : Std.Usize), i.val ≤ n.val + 2 → n.val - i.val ≤ k →
      ∃ v, Aegis.IsOneBitCharacter.is_one_bit_character_loop bits n i = ok v ∧
        v.val ≤ n.val + 2 := by
  -- bound on index: if i.val ≤ n.val + 2 ≤ 1002 then i.val + 2 < 2 ^ numBits
  have hbound : ∀ (i : Std.Usize), i.val ≤ n.val + 2 →
      i.val + 2 < 2 ^ UScalarTy.Usize.numBits := by
    intro i hi
    have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hle_num : 32 ≤ UScalarTy.Usize.numBits := by
      rw [heq]; exact System.Platform.le_numBits
    have h32 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) hle_num
    have h1002 : (1002 : ℕ) < 2 ^ 32 := by norm_num
    omega
  intro k
  induction k with
  | zero =>
      intro i hi hk
      -- n.val - i.val ≤ 0 means i.val ≥ n.val, so the loop terminates immediately
      have hge : n.val ≤ i.val := by omega
      rw [loop_eq bits n i,
        is_one_bit_character_loop_body_eq_done bits n i (hbound i hi) hge, bind_tc_ok]
      exact ⟨i, rfl, hi⟩
  | succ k ih =>
      intro i hi hk
      by_cases hlt : i.val < n.val
      · have hnb : 32 ≤ UScalarTy.Usize.numBits := by
          have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          rw [heq]; exact System.Platform.le_numBits
        have h1002 : (1002 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
          have h32 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hnb
          norm_num at h32 ⊢
          omega
        have h1v : (1#usize : Std.Usize).val = 1 := rfl
        have h2v : (2#usize : Std.Usize).val = 2 := rfl
        obtain ⟨i1, hi1, hi1v⟩ := uscalar_add_eq_ok i (1#usize) (by
          rw [h1v]; omega)
        obtain ⟨i3, hi3, hi3v⟩ := uscalar_add_eq_ok i (2#usize) (by
          rw [h2v]; omega)
        by_cases hlt1 : (i1 < n)
        · have hlt1v : i1.val < n.val := hlt1
          have hiv : i.val < n.val := by omega
          obtain ⟨i2, hi2⟩ := index_usize_eq_ok bits i (by rw [← hlen]; exact hiv)
          by_cases hz : (i2 = 0#i64)
          · -- body = ok (cont i1)
            have hbody : Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i
                = ok (ControlFlow.cont i1) := by
              unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
              rw [hi1, hi3, Std.pure_bind, if_pos hlt1, hi2, Std.pure_bind, if_pos hz]
            rw [loop_eq bits n i, hbody, bind_tc_ok]
            exact ih i1 (by omega) (by omega)
          · -- body = ok (cont i3)
            have hbody : Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i
                = ok (ControlFlow.cont i3) := by
              unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
              rw [hi1, hi3, Std.pure_bind, if_pos hlt1, hi2, Std.pure_bind, if_neg hz]
              exact bind_tc_ok i3 (fun i3 => ok (ControlFlow.cont i3))
            rw [loop_eq bits n i, hbody, bind_tc_ok]
            exact ih i3 (by omega) (by omega)
        · -- body = ok (done i)
          have hbody : Aegis.IsOneBitCharacter.is_one_bit_character_loop.body bits n i
              = ok (ControlFlow.done i) := by
            unfold Aegis.IsOneBitCharacter.is_one_bit_character_loop.body
            rw [hi1, hi3, Std.pure_bind, if_neg hlt1]
          rw [loop_eq bits n i, hbody, bind_tc_ok]
          exact ⟨i, rfl, by omega⟩
      · -- i.val ≥ n.val: body returns done immediately
        have hge : n.val ≤ i.val := by omega
        rw [loop_eq bits n i,
          is_one_bit_character_loop_body_eq_done bits n i (hbound i hi) hge, bind_tc_ok]
        exact ⟨i, rfl, hi⟩


/-- The function returns a result r and does not fail (no panic, overflow, out-of-bounds access, or other failure) for every input satisfying the preconditions.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_2 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r := by
  -- `Slice.len bits` is the length of the underlying list, as a `Usize`.
  have hlenU : (Slice.len bits).val = bits.val.length := rfl
  have hn1000 : (Slice.len bits).val ≤ 1000 := by rw [hlenU, hlen]; exact hle
  -- the loop starting at 0 returns `ok` of some value
  obtain ⟨v, hv, hvbound⟩ := is_one_bit_character_loop_returns_ok bits (Slice.len bits) hn1000 hlenU
    (bits.val.length) (UScalar.ofNat 0) (by simp) (by simp)
  -- The function reduces to `ok (decide (...))`; rewrite to that form.
  have key : Aegis.IsOneBitCharacter.is_one_bit_character bits
      = (Aegis.IsOneBitCharacter.is_one_bit_character_loop bits (Slice.len bits) 0#usize
          >>= fun i => (i + 1#usize) >>= fun i1 => ok (decide (i1 = Slice.len bits))) :=
    rfl
  rw [key, hv, bind_tc_ok]
  -- reduce `v + 1#usize` to `ok (v + 1#usize)`
  have hbound : v.val + (1#usize : Std.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
    have hb : (1#usize : Std.Usize).val = 1 := rfl
    rw [hb]
    have hle_num : 32 ≤ UScalarTy.Usize.numBits := by
      have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rw [heq]; exact System.Platform.le_numBits
    have h32 : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) hle_num
    -- v.val ≤ len + 2 ≤ 1002, so v.val + 1 < 2^32 ≤ 2^numBits
    have hvlen : v.val ≤ (Slice.len bits).val + 2 := hvbound
    omega
  obtain ⟨z, hz, _⟩ := uscalar_add_eq_ok v (1#usize) hbound
  rw [hz, bind_tc_ok]
  exact ⟨_, rfl⟩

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
