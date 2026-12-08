import Aegis.IsOneBitCharacter.Code.Funs

/-
Proof of `spec_7` (1-bit-and-2-bit-characters).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsOneBitCharacter.Code.LoopHelper

/-!
# Helper: a pure ℕ computation mirroring `is_one_bit_character_loop`.

We define `runOn l i` computing the index where the loop terminates, starting
from `i`, walking the list `l` according to the rule: at index `i`, if the bit
`l[i]` is `0` step by `1`, otherwise step by `2`; stop when the next index would
be at least `length`.  The function returns `true` iff `(runOn l i + 1) = length`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.IsOneBitCharacter

/-- The pure ℕ computation mirroring the loop, defined by recursion on the
remaining distance to the end of the list. -/
def runOn (l : List Std.I64) (i : ℕ) : ℕ :=
  if h : i + 1 < l.length then
    if l[i]! = (0#i64) then runOn l (i + 1) else runOn l (i + 2)
  else i
termination_by l.length - i
decreasing_by
  · omega
  · omega

/-- Unfolding equation for the loop combinator. -/
theorem loop_eq {α β : Type} (f : α → Result (ControlFlow α β)) (i : α) :
    loop f i = f i >>= fun x => match x with
      | ControlFlow.cont a => loop f a
      | ControlFlow.done y => ok y := by
  rw [loop.eq_def]; rfl

/-- The number of bits of `Std.Usize` is at least 32. -/
theorem usize_numBits_ge : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits :=
  System.Platform.le_numBits

/-- For small arguments, safe-arithmetic addition by `k` is successful. -/
theorem UScalar_add_ok (i : Std.Usize) (k : ℕ) (hk : k ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)
    (h : i.val + k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    i + (UScalar.ofNat k hk) = ok (⟨i.val + k, h⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (UScalar.ofNat k hk) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNat
  simp only [Aeneas.Std.UScalar.check_bounds]
  rw [dif_pos (by simpa using h)]
  rfl

/-- Unfolding equation for `runOn`. -/
theorem runOn_eq (l : List Std.I64) (i : ℕ) :
    runOn l i = if h : i + 1 < l.length then
      if l[i]! = (0#i64) then runOn l (i + 1) else runOn l (i + 2)
      else i := by
  rw [runOn]

/-- The length of the underlying list equals `Slice.len`. -/
theorem list_len_eq (bits : Slice Std.I64) :
    bits.val.length = bits.len := by
  simp [Slice.val]

/-- Computation rule for `index_usize` on a concrete nat index. -/
theorem index_usize_eq (bits : Slice Std.I64) (j : Std.Usize) :
    Slice.index_usize bits j =
      ((match bits[j]? with
        | none => fail Error.arrayOutOfBounds
        | some x => ok x : Result Std.I64)) := by
  unfold Aeneas.Std.Slice.index_usize
  rcases h : bits[j]? with _ | x <;> rfl

theorem slice_getElem_eq (bits : Slice Std.I64) (i : ℕ)
    (hi : i < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (bits[(⟨i, hi⟩ : Std.Usize)]?) = bits.val[i]? := by rfl

/-- The bound `i.val + 1 < 2^numBits` whenever `i.val < n ≤ 1000`. -/
theorem add_one_bound (i : ℕ) (hi : i < 1000) :
    i + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h : (1000 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    calc (1000 : ℕ) < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hh
  omega

/-- `runOn` never exceeds the length of the list. -/
theorem runOn_le_length (l : List Std.I64) (i : ℕ) (hi : i ≤ l.length) :
    runOn l i ≤ l.length := by
  induction h : l.length - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst h
    rw [runOn_eq]
    by_cases hlt : i + 1 < l.length
    · by_cases hz : l[i]! = (0#i64)
      · rw [dif_pos hlt, if_pos hz]
        exact ih _ (by omega) (i + 1) (by omega) rfl
      · rw [dif_pos hlt, if_neg hz]
        exact ih _ (by omega) (i + 2) (by omega) rfl
    · rw [dif_neg hlt]; exact hi

/-- Unfolding of the loop body. -/
theorem body_eq (bits : Slice Std.I64) (N : Std.Usize) (i : Std.Usize) :
    is_one_bit_character_loop.body bits N i =
      (i + 1#usize) >>= fun i1 =>
        if i1 < N
        then (Slice.index_usize bits i) >>= fun i2 =>
              if i2 = (0#i64) then ok (cont i1)
              else (i + 2#usize) >>= fun i3 => ok (cont i3)
        else ok (done i) := by
  rfl

/-- The loop result equals the pure `runOn` value, by strong induction on the
distance from the index to the end. -/
theorem loop_eq_runOn (bits : Slice Std.I64) (N : Std.Usize)
    (hn : bits.val.length = N.val) (hN : N.val ≤ 1000) :
    ∀ d (i : ℕ) (hi : i < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) (hle : i ≤ N.val),
      N.val - i ≤ d →
      ∃ (r : Std.Usize), r.val = runOn bits.val i ∧
        is_one_bit_character_loop bits N (⟨i, hi⟩ : Std.Usize) = ok r := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi hle hdist
    -- bound facts
    have hlt : (1000 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
      calc (1000 : ℕ) < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hh
    unfold is_one_bit_character_loop
    rw [loop_eq, body_eq]
    by_cases hiN : i + 1 < N.val
    · -- continue branch: i + 1 < N.val, so i < N.val ≤ 1000
      have hb1 : i + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
      have e1 : (⟨i, hi⟩ : Std.Usize) + 1#usize = ok (⟨i + 1, hb1⟩ : Std.Usize) :=
        UScalar_add_ok (⟨i, hi⟩ : Std.Usize) 1
          (by simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; decide) hb1
      have hNlt : ((⟨i + 1, hb1⟩ : Std.Usize) < N) := by
        show i + 1 < N.val; exact hiN
      by_cases hb0 : bits.val[i]? = some (0#i64)
      · -- bit is 0, step by 1
        have hib : i < bits.val.length := by rw [hn]; omega
        have hq : bits.val[i]? = some (bits.val[i]) := List.getElem?_eq_getElem hib
        have hbit0 : bits.val[i]! = (0#i64) := by
          have hval : bits.val[i]! = bits.val[i] := List.getElem!_of_getElem? hq
          rw [hval]
          have := hb0
          rw [hq] at this
          exact Option.some.inj this
        have e2 : Slice.index_usize bits (⟨i, hi⟩ : Std.Usize) = ok (0#i64) := by
          rw [index_usize_eq, slice_getElem_eq bits i hi, hb0]
        -- recurse
        obtain ⟨r, hr_val, hr_loop⟩ := ih (N.val - (i + 1)) (by omega) (i + 1)
          (by omega) (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [hr_val]
          show runOn bits.val (i + 1) = runOn bits.val i
          conv_rhs => rw [runOn_eq]
          rw [dif_pos (show i + 1 < bits.val.length by rw [hn]; omega),
            if_pos hbit0]
        · rw [e1, bind_tc_ok, if_pos hNlt, e2, bind_tc_ok, if_pos rfl, bind_tc_ok]
          exact hr_loop
      · -- bit is not 0, step by 2
        have hib : i < bits.val.length := by rw [hn]; omega
        have hq : bits.val[i]? = some (bits.val[i]) := List.getElem?_eq_getElem hib
        have hbit : ¬ (bits.val[i]! = (0#i64)) := by
          intro h
          apply hb0
          have hval : bits.val[i]! = bits.val[i] := List.getElem!_of_getElem? hq
          rw [hq]
          have : bits.val[i] = (0#i64) := by rw [← hval]; exact h
          rw [this]
        have e2 : Slice.index_usize bits (⟨i, hi⟩ : Std.Usize) = ok bits.val[i] := by
          rw [index_usize_eq, slice_getElem_eq bits i hi, hq]
        have hb2 : i + 2 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
        have e3 : (⟨i, hi⟩ : Std.Usize) + 2#usize = ok (⟨i + 2, hb2⟩ : Std.Usize) := by
          exact UScalar_add_ok (⟨i, hi⟩ : Std.Usize) 2
            (by rw [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; norm_num [Aeneas.Std.U32.rMax]) hb2
        obtain ⟨r, hr_val, hr_loop⟩ := ih (N.val - (i + 2)) (by omega) (i + 2)
          (by omega) (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [hr_val]
          show runOn bits.val (i + 2) = runOn bits.val i
          conv_rhs => rw [runOn_eq]
          rw [dif_pos (show i + 1 < bits.val.length by rw [hn]; omega),
            if_neg hbit]
        have hbit' : ¬ (bits.val[i] = (0#i64)) := by
          intro h
          apply hbit
          have hval : bits.val[i]! = bits.val[i] := List.getElem!_of_getElem? hq
          rw [hval, h]
        · rw [e1, bind_tc_ok, if_pos hNlt, e2, bind_tc_ok, if_neg hbit', e3, bind_tc_ok,
            bind_tc_ok]
          exact hr_loop
    · -- termination branch: i + 1 ≥ N.val, done i
      have hb1 : i + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
        have hh : (1000 : ℕ) < 2 ^ 32 := by norm_num
        have hge : (2 : ℕ) ^ 32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
        omega
      have e1 : (⟨i, hi⟩ : Std.Usize) + 1#usize = ok (⟨i + 1, hb1⟩ : Std.Usize) :=
        UScalar_add_ok (⟨i, hi⟩ : Std.Usize) 1
          (by simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; decide) hb1
      rw [e1]
      have hnot : ¬ ((⟨i + 1, hb1⟩ : Std.Usize) < N) := by
        show ¬ (i + 1 < N.val); omega
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · show (⟨i, hi⟩ : Std.Usize).val = runOn bits.val i
        have hlen : ¬ (i + 1 < bits.val.length) := by rw [hn]; exact hiN
        rw [runOn_eq, dif_neg hlen]
        rfl
      · rw [bind_tc_ok, if_neg hnot, bind_tc_ok]

/-- Binding `ok r` with any continuation reduces to applying the continuation. -/
theorem bind_ok_reduce {α β : Type} (r : α) (f : α → Result β) :
    Bind.bind (ok r : Result α) f = f r := by
  rw [show (Bind.bind (ok r : Result α) f) = (ok r : Result α) >>= f from rfl,
    bind_tc_ok]

/-- Walking the list from index `i + k` is the same as walking the list dropped
by `k` from index `i`, with the stopping index shifted by `k`. -/
theorem runOn_drop (l : List Std.I64) (k i : ℕ) :
    runOn l (i + k) = runOn (l.drop k) i + k := by
  induction
    h : l.length - (i + k) using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst h
    have hlen_drop : (l.drop k).length = l.length - k := List.length_drop
    by_cases hlt : i + k + 1 < l.length
    · -- both continue
      have hlt' : i + 1 < (l.drop k).length := by rw [hlen_drop]; omega
      have hdrop_eq : (l.drop k)[i] = l[i + k] := by
        have h := List.getElem_drop' (xs := l) (i := k) (j := i) (by omega)
        rw [← h]; ring_nf
      have hbit : (l.drop k)[i]! = l[i + k]! := by
        have hq : (l.drop k)[i]? = some ((l.drop k)[i]) :=
          List.getElem?_eq_getElem (by rw [hlen_drop]; omega)
        have hq2 : l[i + k]? = some (l[i + k]) :=
          List.getElem?_eq_getElem (by omega)
        rw [List.getElem!_of_getElem? hq, List.getElem!_of_getElem? hq2, hdrop_eq]
      conv_lhs => rw [runOn_eq]
      conv_rhs => rw [runOn_eq]
      by_cases hz0 : l[i + k]! = (0#i64)
      · rw [dif_pos hlt, if_pos hz0, dif_pos hlt', if_pos (by rw [hbit]; exact hz0)]
        -- runOn l (i+k+1) = runOn l ((i+1)+k), recurse at drop index i+1
        have key := ih (l.length - ((i + 1) + k)) (by omega) (i + 1) rfl
        rw [show i + 1 + k = i + k + 1 from by ring] at key
        rw [key]
      · rw [dif_pos hlt, if_neg hz0, dif_pos hlt', if_neg (by rw [hbit]; exact hz0)]
        have key := ih (l.length - ((i + 2) + k)) (by omega) (i + 2) rfl
        rw [show i + 2 + k = i + k + 2 from by ring] at key
        rw [key]
    · -- both terminate
      have hnot : ¬ (i + k + 1 < l.length) := hlt
      have hnot' : ¬ (i + 1 < (l.drop k).length) := by rw [hlen_drop]; omega
      conv_lhs => rw [runOn_eq]
      conv_rhs => rw [runOn_eq]
      rw [dif_neg hnot, dif_neg hnot']

/-- If the bit at index `0` is not `0` and `1 < N`, the loop from index `0`
reduces to the loop from index `2`. -/
theorem loop_zero_eq_two (bits : Slice Std.I64) (N : Std.Usize)
    (hN : 1 < N.val) (hpos : 1 ≤ bits.val.length)
    (hbit : bits.val[0]! ≠ (0#i64)) :
    is_one_bit_character_loop bits N (0#usize) =
      is_one_bit_character_loop bits N (⟨2, by
        have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
        calc (2 : ℕ) < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) hh⟩ : Std.Usize) := by
  have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
  have hi0 : (0 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    calc (0 : ℕ) < 1 := by norm_num
      _ ≤ 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hh
  have hb1 : (1 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    calc (1 : ℕ) < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hh
  have hb2 : (2 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    calc (2 : ℕ) < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hh
  have hbit0 : bits.val[0]? = some (bits.val[0]) :=
    List.getElem?_eq_getElem (by omega)
  unfold is_one_bit_character_loop
  rw [loop_eq, body_eq]
  -- (0#usize) = ⟨0, hi0⟩ definitionally
  have e1 : (0#usize : Std.Usize) + 1#usize = ok (⟨1, hb1⟩ : Std.Usize) := by
    have := UScalar_add_ok (0#usize : Std.Usize) 1
      (by simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; decide) hb1
    simpa using this
  have e02 : (0#usize : Std.Usize) + 2#usize = ok (⟨2, hb2⟩ : Std.Usize) := by
    have := UScalar_add_ok (0#usize : Std.Usize) 2
      (by rw [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; norm_num [Aeneas.Std.U32.rMax]) hb2
    simpa using this
  have eindex : Slice.index_usize bits (0#usize) = ok (bits.val[0]) := by
    rw [index_usize_eq]
    show (match bits[(0#usize : Std.Usize)]? with
      | none => fail Error.arrayOutOfBounds | some x => ok x) = _
    rw [show ((0#usize : Std.Usize)) = (⟨0, hi0⟩ : Std.Usize) from rfl,
      slice_getElem_eq bits 0 hi0, hbit0]
  -- reduce the bind chain
  rw [e1, bind_tc_ok]
  rw [if_pos (show ((_ : Std.Usize) < N) from by show (1 : ℕ) < N.val; exact hN)]
  rw [eindex, bind_tc_ok]
  rw [if_neg (by
    intro h
    apply hbit
    have hval : bits.val[0]! = bits.val[0] := List.getElem!_of_getElem? hbit0
    rw [hval]; exact h)]
  rw [e02]
  simp only [bind_tc_ok]

/-- Reduction of the outer body of `is_one_bit_character` on a successful
addition. -/
theorem body_ok_reduce (r : Std.Usize) (N : Std.Usize)
    (hbound : r.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (do let i1 ← r + 1#usize; ok (decide (i1 = N)) : Result Bool)
      = ok (decide (r.val + 1 = N.val)) := by
  have hadd : r + 1#usize = ok (⟨r.val + 1, hbound⟩ : Std.Usize) := by
    have hle1 : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
      simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; decide
    exact UScalar_add_ok r 1 hle1 hbound
  rw [hadd]
  have key : (do let i1 ← ok (⟨r.val + 1, hbound⟩ : Std.Usize); ok (decide (i1 = N)) : Result Bool)
      = ok (decide ((⟨r.val + 1, hbound⟩ : Std.Usize) = N)) :=
    bind_ok_reduce (⟨r.val + 1, hbound⟩ : Std.Usize)
      (fun i1 => ok (decide (i1 = N)))
  rw [key]
  congr 1
  rw [decide_eq_decide]
  constructor
  · intro h
    exact congrArg (fun z : Std.Usize => z.val) h
  · intro h
    have hval : (⟨r.val + 1, hbound⟩ : Std.Usize).val = N.val := h
    exact congrArg (fun f : Fin _ => (⟨f.val, f.isLt⟩ : Std.Usize)) (Fin.ext hval)

end Aegis.IsOneBitCharacter

end -- Aegis.IsOneBitCharacter.Code.LoopHelper

/-!
# Specifications of `Aegis.IsOneBitCharacter.is_one_bit_character`

LeetCode problem `1-bit-and-2-bit-characters`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

#check @bind_tc_ok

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
  classical
  -- length of the dropped slice
  have hdrop_len : (dropSlice bits 2).val.length = n - 2 := by
    rw [dropSlice_val, List.length_drop, hlen]
  -- N for bits
  have hNbits : bits.val.length = (Slice.len bits).val := by
    simpa using Aegis.IsOneBitCharacter.list_len_eq bits
  -- bit at index 0 is 1, hence ≠ 0
  have hbit0 : bits.val[0]! ≠ (0#i64) := by
    have hval : bits.val[0]! = bits.val[0] :=
      List.getElem!_of_getElem? (List.getElem?_eq_getElem (by omega))
    rw [hval]
    intro hcontra
    have hthis := h0
    unfold bitAt at hthis
    have hq : bits.val[0]? = some (bits.val[0]) :=
      List.getElem?_eq_getElem (by omega)
    rw [hq] at hthis
    simp only [Option.map_some] at hthis
    have hval : (bits.val[0]).val = (1 : ℤ) := Option.some.inj hthis
    have heq : (bits.val[0]).val = (0#i64).val := congrArg (fun z => z.val) hcontra
    rw [hval] at heq
    exact absurd heq (by decide)
  -- bound facts
  have hNbits_le : (Slice.len bits).val ≤ 1000 := by rw [← hNbits, hlen]; exact hle
  have hNbits_gt : 1 < (Slice.len bits).val := by rw [← hNbits]; omega
  -- N for dropSlice
  have hNdrop : (dropSlice bits 2).val.length = (Slice.len (dropSlice bits 2)).val := by
    simpa using Aegis.IsOneBitCharacter.list_len_eq (dropSlice bits 2)
  have hNdrop_le : (Slice.len (dropSlice bits 2)).val ≤ 1000 := by
    rw [← hNdrop, hdrop_len]; omega
  -- bound helper for index 2
  have hb2 : (2 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    calc (2 : ℕ) < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hh
  -- loop on bits from index 0 equals loop from index 2
  have hzero := Aegis.IsOneBitCharacter.loop_zero_eq_two bits (Slice.len bits)
    hNbits_gt (by omega) hbit0
  -- runOn for bits at index 2
  obtain ⟨r, hr_val, hr_loop⟩ :=
    Aegis.IsOneBitCharacter.loop_eq_runOn bits (Slice.len bits) hNbits hNbits_le
      ((Slice.len bits).val - 2) 2 hb2 (by omega) (by omega)
  -- runOn for dropSlice from index 0
  obtain ⟨r', hr'_val, hr'_loop⟩ :=
    Aegis.IsOneBitCharacter.loop_eq_runOn (dropSlice bits 2) (Slice.len (dropSlice bits 2))
      hNdrop hNdrop_le ((Slice.len (dropSlice bits 2)).val) 0
      (by
        have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
        calc (0 : ℕ) < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) hh)
      (by omega) (by omega)
  -- relate the two runOn values
  have hrel : r.val = r'.val + 2 := by
    rw [hr_val, hr'_val]
    have := Aegis.IsOneBitCharacter.runOn_drop bits.val 2 0
    simpa using this
  -- N' value
  have hN'val : (Slice.len (dropSlice bits 2)).val = n - 2 := by
    rw [← hNdrop, hdrop_len]
  -- bounds on the runOn values
  have hhbig : (1024 : ℕ) ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    calc (1024 : ℕ) ≤ 2 ^ 32 := by norm_num
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) hh
  have hr_le : r.val ≤ 1000 := by
    rw [hr_val]
    have := Aegis.IsOneBitCharacter.runOn_le_length bits.val 2 (by omega)
    omega
  have hr'_le : r'.val ≤ 1000 := by
    rw [hr'_val]
    have := Aegis.IsOneBitCharacter.runOn_le_length (dropSlice bits 2).val 0 (by omega)
    omega
  have hNn : (Slice.len bits).val = n := by omega
  -- reduce the result on bits
  have hb_res : Aegis.IsOneBitCharacter.is_one_bit_character bits
      = ok (decide (r.val + 1 = n)) := by
    have hbound : r.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
    have hadd : r + 1#usize = ok (⟨r.val + 1, hbound⟩ : Std.Usize) := by
      have hle1 : (1 : ℕ) ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
        simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax]; decide
      exact Aegis.IsOneBitCharacter.UScalar_add_ok r 1 hle1 hbound
    simp only [Aegis.IsOneBitCharacter.is_one_bit_character]
    rw [hzero, hr_loop]
    rw [show ((do let i ← ok r; let i1 ← i + 1#usize; ok (decide (i1 = Slice.len bits)) : Result Bool))
        = (do let i1 ← r + 1#usize; ok (decide (i1 = Slice.len bits)) : Result Bool) from
      Aegis.IsOneBitCharacter.bind_ok_reduce r _]
    rw [Aegis.IsOneBitCharacter.body_ok_reduce r (Slice.len bits) hbound, hNn]
  -- reduce the result on the dropped slice
  have hd_res : Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 2)
      = ok (decide (r'.val + 1 = n - 2)) := by
    simp only [Aegis.IsOneBitCharacter.is_one_bit_character]
    have hb0 : (0 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have hh : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
      calc (0 : ℕ) < 2 ^ 32 := by norm_num
        _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) hh
    conv_lhs => rw [show (0#usize : Std.Usize) = (⟨0, hb0⟩ : Std.Usize) from rfl]
    rw [hr'_loop]
    rw [show ((do let i ← ok r'; let i1 ← i + 1#usize; ok (decide (i1 = Slice.len (dropSlice bits 2))) : Result Bool))
        = (do let i1 ← r' + 1#usize; ok (decide (i1 = Slice.len (dropSlice bits 2))) : Result Bool) from
      Aegis.IsOneBitCharacter.bind_ok_reduce r' _]
    have hbound : r'.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
    rw [Aegis.IsOneBitCharacter.body_ok_reduce r' (Slice.len (dropSlice bits 2)) hbound, hN'val]
  -- conclude
  refine ⟨decide (r'.val + 1 = n - 2), ?_, ?_⟩
  · rw [hb_res]
    congr 1
    rw [decide_eq_decide]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · omega
    · omega
  · rw [hd_res]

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

/-! ## Helper lemmas for the loop combinator and slice manipulation. -/

open Aeneas Aeneas.Std Result ControlFlow

/-- Unfolding equation for the loop combinator. -/
theorem loop_eq {α β : Type} (f : α → Result (ControlFlow α β)) (i : α) :
    loop f i = f i >>= fun x => match x with
      | ControlFlow.cont a => loop f a
      | ControlFlow.done y => ok y := by
  rw [loop.eq_def]; rfl

end AegisSpec.IsOneBitCharacter
