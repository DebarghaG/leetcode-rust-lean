import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_11` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.TrailingZerosAux

/-!
# Evaluation lemmas for `has_trailing_zeros_loop`

The loop counts even-valued entries of a slice of `Std.I64`.  We prove a
value-characterization: starting from index `i` with accumulator `even_count`,
the loop terminates with value `even_count + (number of even entries in
nums.val[i .. len))`.

The scalar arithmetic in the Aeneas `Std.I64`/`Std.Usize` monads lives in a
`Result`-wrapped effect; scalar operations return `Result` so that each step
must be bound.  We record the reduction of these operations and use them to
evaluate one loop iteration.
-/

open Aeneas Aeneas.Std
open Aegis.HasTrailingZeros

namespace Aegis.HasTrailingZeros.Aux

/-- The slice index helper, as a `Result.ok`. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize)
    (hlen : i < nums.len) :
    nums.index_usize i = Aeneas.Std.Result.ok (nums.val[i.val]'hlen) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show nums[i]? = nums.val[i.val]? from rfl, List.getElem?_eq_getElem hlen]

/-- Modding by `2` returns the truncated remainder as a scalar value. -/
theorem mod_two_eq (v : Std.I64) :
    v % 2#i64 = Aeneas.Std.Result.ok (⟨v.bv.srem (2#i64).bv⟩ : Std.I64) := by
  show v.rem (2#i64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [if_pos (by decide)]

/-- The value of the truncated remainder equals `tmod`. -/
theorem mod_two_val (v : Std.I64) :
    (⟨v.bv.srem (2#i64).bv⟩ : Std.I64).val = v.val.tmod 2 := by
  show (v.bv.srem (2#i64).bv).toInt = v.val.tmod 2
  rw [BitVec.toInt_srem]
  rfl

/-- For nonnegative integers, truncated modulo and Euclidean modulo agree. -/
theorem tmod_two_eq_emod (a : Int) (ha : 0 ≤ a) : a.tmod 2 = a % 2 :=
  Int.tmod_eq_emod_of_nonneg ha

/-- Addition of two in-range scalars returns their sum as a value. -/
theorem add_val (x y : Std.I64)
    (hb : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ x.val + y.val ∧
      x.val + y.val ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    ∃ w : Std.I64, x + y = Aeneas.Std.Result.ok w ∧ w.val = x.val + y.val := by
  refine ⟨Aeneas.Std.I64.ofInt (x.val + y.val) hb, ?_, ?_⟩
  · show x.add y = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true := by
      unfold Aeneas.Std.IScalar.check_bounds
      rw [decide_eq_true_eq]
      have := Aeneas.Std.IScalar.bound_suffices IScalarTy.I64 (x.val + y.val) hb
      simpa [IScalarTy.numBits] using this
    rw [dif_pos this]
    rfl
  · show (Aeneas.Std.I64.ofInt (x.val + y.val) _).val = x.val + y.val
    unfold Aeneas.Std.I64.ofInt
    exact Aeneas.Std.IScalar.ofInt_val_eq _

/-- Incrementing a `Usize` returns the successor. -/
theorem usize_inc (i : Std.Usize)
    (hi : i.val + 1 ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    i + 1#usize = Aeneas.Std.Result.ok (Aeneas.Std.UScalar.ofNat (i.val + 1) hi) := by
  show i.add (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i.val + (1#usize).val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    show i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
    have hc := Aeneas.Std.UScalar.cMax_eq_pow_cNumBits Aeneas.Std.UScalarTy.Usize
    have hle := Aeneas.Std.UScalarTy.cNumBits_le Aeneas.Std.UScalarTy.Usize
    have hmono : 2 ^ Aeneas.Std.UScalarTy.Usize.cNumBits ≤
        2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by norm_num) hle
    omega
  rw [dif_pos hb]
  rfl

/-- One iteration of the loop, reducing the body to a single `cont` step. -/
theorem body_step (nums : Slice Std.I64) (even_count : Std.I64) (i : Std.Usize)
    (hlen : i < nums.len)
    (hv1 : 1 ≤ (nums.val[i.val]'hlen).val)
    (hiub : i.val < Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)
    (hcb : 0 ≤ even_count.val ∧ even_count.val + 1 ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) :
    ∃ (ec' : Std.I64) (j : Std.Usize),
      j.val = i.val + 1 ∧
      has_trailing_zeros_loop.body nums even_count i
        = Aeneas.Std.Result.ok
            (ControlFlow.cont ((ec', j) : Std.I64 × Std.Usize)) ∧
      ec'.val = even_count.val + (if (nums.val[i.val]'hlen).val % 2 = 0 then 1 else 0) := by
  rw [has_trailing_zeros_loop.body.eq_1, if_pos hlen]
  rw [index_usize_eq nums i hlen]
  simp only [bind_ok]
  set v : Std.I64 := nums.val[i.val]'hlen with hvdef
  rw [mod_two_eq v]
  simp only [bind_ok]
  -- condition: v.bv.srem 2#i64.bv = 0#i64
  -- equivalence with v.val % 2 = 0
  have hcond : ((⟨v.bv.srem (2#i64).bv⟩ : Std.I64) = (0#i64)) ↔ (v.val % 2 = 0) := by
    have hzval : (0#i64).val = 0 := by decide
    constructor
    · intro h
      have hval : (⟨v.bv.srem (2#i64).bv⟩ : Std.I64).val = (0#i64).val := by rw [h]
      rw [mod_two_val v, hzval] at hval
      have heq := tmod_two_eq_emod v.val (show (0:Int) ≤ v.val by omega)
      rw [heq] at hval
      exact hval
    · intro h
      have hvv : (⟨v.bv.srem (2#i64).bv⟩ : Std.I64).val = v.val.tmod 2 := mod_two_val v
      have hval_eq : (⟨v.bv.srem (2#i64).bv⟩ : Std.I64).val = (0#i64).val := by
        rw [hvv, hzval, tmod_two_eq_emod v.val (show (0:Int) ≤ v.val by omega), h]
      exact IScalar.val_eq_imp _ _ hval_eq
  -- the Usize successor
  have hi1 : i.val + 1 ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
    omega
  have hj0eq := usize_inc i hi1
  set j0 : Std.Usize := Aeneas.Std.UScalar.ofNat (i.val + 1) hi1 with hj0def
  have hj0 : i + 1#usize = Result.ok j0 := hj0eq
  have hj0val : j0.val = i.val + 1 := by rw [hj0def]; rfl
  have hone : (1#i64).val = 1 := by decide
  have hcm : Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ (0 : Int) := by
    decide
  -- generalize the Usize successor so that rewriting does not trigger its reduction
  have hj0' : ∀ e : Std.I64,
      (do let i4 ← i + 1#usize;
          (Result.ok (ControlFlow.cont (e, i4)) :
            Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)))
        = Result.ok (ControlFlow.cont (e, j0)) := by
    intro e
    rw [hj0, bind_ok]
  by_cases hpar : v.val % 2 = 0
  · -- then-branch
    rw [if_pos (hcond.mpr hpar)]
    obtain ⟨w, hw, hwv⟩ := add_val even_count (1#i64)
      ⟨by show Aeneas.Std.IScalar.cMin IScalarTy.I64 ≤ even_count.val + (1#i64).val
          rw [hone]; omega, by rw [hone]; exact hcb.2⟩
    refine ⟨w, j0, hj0val, ?_, ?_⟩
    · rw [hw, bind_ok, hj0']
    · rw [hwv, hone, if_pos hpar]
  · -- else-branch
    rw [if_neg (by rw [hcond]; exact fun h => hpar h)]
    refine ⟨even_count, j0, hj0val, ?_, ?_⟩
    · rw [bind_ok, hj0']
    · rw [if_neg hpar]; ring

/-- The number of even-valued entries in `nums.val` starting at index `start`
and spanning `m` consecutive indices. -/
def evenValCount (nums : Slice Std.I64) (start : Nat) : Nat → Nat
  | 0 => 0
  | (m + 1) =>
      (if start < nums.val.length ∧ (nums.val[start]!).val % 2 = 0 then 1 else 0)
        + evenValCount nums (start + 1) m

/-- The recurrence used in the induction step. -/
theorem evenValCount_succ (nums : Slice Std.I64) (start m : Nat) :
    evenValCount nums start (m + 1)
      = (if start < nums.val.length ∧ (nums.val[start]!).val % 2 = 0 then 1 else 0)
        + evenValCount nums (start + 1) m := rfl

/-- The count never exceeds the span length. -/
theorem evenValCount_le (nums : Slice Std.I64) (start m : Nat) :
    evenValCount nums start m ≤ m := by
  induction m generalizing start with
  | zero => rfl
  | succ k ih =>
      rw [evenValCount_succ]
      have := ih (start + 1)
      split <;> omega

/-- `evenValCount` equals the number of even-valued entries in the window
`nums.val[start .. start+m)`. -/
theorem evenValCount_eq_countP (nums : Slice Std.I64) (start m : Nat) :
    evenValCount nums start m =
      ((nums.val.drop start).take m).countP (fun v => v.val % 2 = 0) := by
  induction m generalizing start with
  | zero => simp [evenValCount]
  | succ k ih =>
      rw [evenValCount_succ, ih (start + 1)]
      by_cases hlen : start < nums.val.length
      · -- drop start l is nonempty: a :: d
        have hds : nums.val.drop start = nums.val[start] :: nums.val.drop (start + 1) :=
          List.drop_eq_getElem_cons hlen
        have hge : nums.val[start]! = nums.val[start] := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
        rw [hge]
        rw [hds, List.take_succ_cons, List.countP_cons]
        by_cases hp : (nums.val[start]).val % 2 = 0
        · rw [if_pos ⟨hlen, hp⟩, if_pos (by simp [hp])]; ring
        · rw [if_neg (by rintro ⟨_, h⟩; exact hp h), if_neg (by simp [hp])]; ring
      · -- drop start l = []  ⟹ start ≥ length
        have hds : nums.val.drop start = [] := List.drop_eq_nil_of_le (by omega)
        have hdrop1 : nums.val.drop (start + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [if_neg (by rintro ⟨h, _⟩; exact hlen h)]
        rw [hds, hdrop1]
        simp

/-- One unfolding step of the loop. -/
theorem loop_eq (nums : Slice Std.I64) (ec : Std.I64) (i : Std.Usize) :
    has_trailing_zeros_loop nums ec i =
      (do let r ← has_trailing_zeros_loop.body nums ec i
          match r with
            | ControlFlow.cont x =>
                Aeneas.Std.loop
                  (fun y => match y with
                    | (even_count1, i1) => has_trailing_zeros_loop.body nums even_count1 i1)
                  x
            | ControlFlow.done x => Result.ok x) := by
  conv_lhs => unfold has_trailing_zeros_loop Aeneas.Std.loop Lean.Order.fix_eq
  dsimp only
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | d <;> rfl

/-- Value characterization of the loop: starting from index `i` with
accumulator `even_count`, after `m` iterations the loop returns
`even_count + (number of even entries in nums.val[i .. i+m))`. -/
theorem loop_value (nums : Slice Std.I64)
    (hrange : ∀ k, k < nums.val.length → 1 ≤ (nums.val[k]!).val)
    (hlen_bound : nums.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize) :
    ∀ (m : Nat) (ec : Std.I64) (i : Std.Usize),
      i.val + m = nums.val.length →
      (0 ≤ ec.val ∧ ec.val + m ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64) →
      ∃ w : Std.I64,
        has_trailing_zeros_loop nums ec i = Aeneas.Std.Result.ok w ∧
          w.val = ec.val + evenValCount nums i.val m := by
  intro m
  induction m with
  | zero =>
      intro ec i heq hcb
      -- i.val = len, so i ≥ len; body returns done ec
      have hlen_eq : i.val = nums.val.length := by omega
      have hge : ¬ (i < nums.len) := by
        intro hlt
        have h : i.val < nums.val.length := Nat.lt_of_succ_le hlt
        omega
      refine ⟨ec, ?_, ?_⟩
      · rw [loop_eq, has_trailing_zeros_loop.body.eq_1, if_neg hge]
        simp only [bind_ok]
      · show ec.val = ec.val + evenValCount nums i.val 0
        simp [evenValCount]
  | succ k ih =>
      intro ec i heq hcb
      have hlenN : i.val < nums.val.length := by omega
      have hlen : i < nums.len := (Bvify.Usize.lt_bv i nums.len).mpr hlenN
      have hiub : i.val < Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
        omega
      have hv1 : 1 ≤ (nums.val[i.val]'hlen).val := by
        have h := hrange i.val hlenN
        have heq : nums.val[i.val]'hlen = nums.val[i.val]! :=
          List.Inhabited_getElem_eq_getElem! nums.val i.val hlenN
        rw [heq]
        exact h
      obtain ⟨ec', j, hjval, hbody, hval⟩ :=
        body_step nums ec i hlen hv1 hiub ⟨hcb.1, by omega⟩
      -- recurse at i+1 with k iterations
      have heq' : j.val + k = nums.val.length := by
        rw [hjval]; omega
      have hcb' : 0 ≤ ec'.val ∧ ec'.val + k ≤ Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
        constructor
        · rw [hval]
          have : (0:Int) ≤ ec.val := hcb.1
          split <;> omega
        · rw [hval]
          have hle := evenValCount_le nums (i.val + 1) k
          split <;> omega
      obtain ⟨w, hw, hwv⟩ := ih ec' j heq' hcb'
      refine ⟨w, ?_, ?_⟩
      · rw [loop_eq, hbody]
        simp only [bind_ok]
        exact hw
      · rw [hwv, hval, evenValCount_succ, hjval]
        have hidx : (nums.val[i.val]'hlen) = nums.val[i.val]! :=
          List.Inhabited_getElem_eq_getElem! nums.val i.val hlenN
        by_cases hc : (nums.val[i.val]'hlen).val % 2 = 0
        · rw [if_pos hc]
          have hc2 : i.val < nums.val.length ∧ (nums.val[i.val]!).val % 2 = 0 :=
            ⟨hlenN, by rw [← hidx]; exact hc⟩
          rw [if_pos hc2]
          push_cast; ring
        · rw [if_neg hc]
          have hc2 : ¬ (i.val < nums.val.length ∧ (nums.val[i.val]!).val % 2 = 0) := by
            intro h; exact hc (by rw [hidx]; exact h.2)
          rw [if_neg hc2]
          push_cast; ring

/-- Value of `has_trailing_zeros` in terms of `evenValCount`: if all entries are
in range and the total count of even entries is at least `2`, the result is
`true`. -/
theorem has_trailing_zeros_ge_two (app : Slice Std.I64)
    (hrange : ∀ k, k < app.val.length → 1 ≤ (app.val[k]!).val)
    (hlen_bound : app.val.length ≤ Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize)
    (h2 : 2 ≤ evenValCount app 0 app.val.length) :
    Aegis.HasTrailingZeros.has_trailing_zeros app = Result.ok true := by
  have hlen0 : (0#usize).val + app.val.length = app.val.length := by
    show (0 : Nat) + app.val.length = app.val.length; ring
  have hcmax : (0 : Int) + (app.val.length : Int) ≤
      Aeneas.Std.IScalar.cMax IScalarTy.I64 := by
    have hval : Aeneas.Std.IScalar.cMax IScalarTy.I64 = (2 ^ 63 - 1 : Int) := by decide
    rw [hval]
    have hle : app.val.length ≤ 4294967295 := by
      have := hlen_bound
      have hcmaxu : Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize = 4294967295 := by rfl
      rw [hcmaxu] at this; omega
    have hnum : (4294967295 : Int) ≤ 2 ^ 63 - 1 := by norm_num
    have hcast : (app.val.length : Int) ≤ 4294967295 := by exact_mod_cast hle
    omega
  obtain ⟨w, hw, hwv⟩ :=
    loop_value app hrange hlen_bound app.val.length 0#i64 0#usize hlen0
      ⟨by decide, hcmax⟩
  have hwval : w.val = evenValCount app 0 app.val.length := by
    rw [hwv]; simp
  unfold Aegis.HasTrailingZeros.has_trailing_zeros
  rw [hw]
  have hge : ((w >= (2#i64)) : Bool) = true := by
    apply decide_eq_true
    have hw2 : (2 : Int) ≤ (w.val : Int) := by
      rw [hwval]
      have : (2 : Int) ≤ ((evenValCount app 0 app.val.length : Nat) : Int) := by
        exact_mod_cast h2
      exact this
    exact hw2
  simp only [bind_ok]
  rw [hge]

end Aegis.HasTrailingZeros.Aux

end -- Aegis.HasTrailingZeros.TrailingZerosAux

/-!
# Specifications of `Aegis.HasTrailingZeros.has_trailing_zeros`

LeetCode problem `check-if-bitwise-or-has-trailing-zeros`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.HasTrailingZeros

  def item (nums : Slice Std.I64) (i : Nat) : Int :=
    match nums.val[i]? with
    | some x => x.val
    | none => 0

  def EvenInt (v : Int) : Prop := ∃ k : Int, v = 2 * k

  def OddInt (v : Int) : Prop := ∃ k : Int, v = 2 * k + 1

  def bor (a b : Int) : Int := ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt

  def orOver (f : Nat → Int) : List Nat → Int
    | [] => 0
    | i :: is => bor (f i) (orOver f is)

  def swapList (l : List Std.I64) (i j : Nat) : List Std.I64 :=
    (l.set i (l[j]!)).set j (l[i]!)

  /-- The function returns a result r, and r = true if and only if there exists a set S of indices such that S is a subset of {0, 1, ..., len(nums)-1}, |S| >= 2, and the bitwise OR of nums[k] over all k in S is even (equivalently, has at least one trailing zero in binary).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r ∧
        (r = true ↔ ∃ S : List Nat, (∀ k ∈ S, k < nums.val.length) ∧ S.Nodup ∧
          2 ≤ S.length ∧ EvenInt (orOver (item nums) S)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r ∧
          (r = true ↔ ∃ S : List Nat, (∀ k ∈ S, k < nums.val.length) ∧ S.Nodup ∧
            2 ≤ S.length ∧ EvenInt (orOver (item nums) S))) := by
    sorry

  /-- For every valid nums, the function returns a result r and does not fail (no panic, no out-of-bounds access, and no arithmetic or bitwise-operation overflow).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r) := by
    sorry

  /-- Whenever the function returns a result r, if there exist distinct indices i and j with 0 <= i < j < len(nums) such that nums[i] is even and nums[j] is even, then r = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        (∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
          EvenInt (item nums j)) →
        r = true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          (∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
            EvenInt (item nums j)) →
          r = true) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then there exist distinct indices i and j with 0 <= i < j < len(nums) such that nums[i] is even and nums[j] is even.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = true →
        ∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
          EvenInt (item nums j) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = true →
          ∃ i j, i < j ∧ j < nums.val.length ∧ EvenInt (item nums i) ∧
            EvenInt (item nums j)) := by
    sorry

  /-- For every valid nums with len(nums) = 2, whenever the function returns a result r, r = true if and only if both nums[0] and nums[1] are even.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hlen2 : nums.val.length = 2) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        (r = true ↔ EvenInt (item nums 0) ∧ EvenInt (item nums 1)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hlen2 : nums.val.length = 2), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          (r = true ↔ EvenInt (item nums 0) ∧ EvenInt (item nums 1))) := by
    sorry

  /-- For every valid nums such that nums[i] is odd for every i with 0 <= i < len(nums), whenever the function returns a result r, r = false.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hodd : ∀ i, i < nums.val.length → OddInt (item nums i)) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hodd : ∀ i, i < nums.val.length → OddInt (item nums i)), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false) := by
    sorry

  /-- For every such nums and nums2 satisfying, for every i with 0 <= i < len(nums), nums[i] is even if and only if nums2[i] is even, whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums2) returns r2, we have r = r2.
    Preconditions: nums and nums2 are slices of 64-bit signed integers, each has length between 2 and 100 inclusive, each entry of each is between 1 and 100 inclusive, and len(nums) = len(nums2). -/
  theorem spec_7 (nums nums2 : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
      (hlen2 : 2 ≤ nums2.val.length) (hlen2' : nums2.val.length ≤ 100)
      (hrange2 : ∀ i, i < nums2.val.length → 1 ≤ item nums2 i ∧ item nums2 i ≤ 100)
      (hlen_eq : nums.val.length = nums2.val.length)
      (heven : ∀ i, i < nums.val.length → (EvenInt (item nums i) ↔ EvenInt (item nums2 i))) :
      ∀ r r2, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums2 = ok r2 → r = r2 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums nums2 : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100)
        (hlen2 : 2 ≤ nums2.val.length) (hlen2' : nums2.val.length ≤ 100)
        (hrange2 : ∀ i, i < nums2.val.length → 1 ≤ item nums2 i ∧ item nums2 i ≤ 100)
        (hlen_eq : nums.val.length = nums2.val.length)
        (heven : ∀ i, i < nums.val.length → (EvenInt (item nums i) ↔ EvenInt (item nums2 i))), ∀ r r2, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums2 = ok r2 → r = r2) := by
    sorry

  /-- For every valid nums and every pair of indices i and j with 0 <= i < j < len(nums), let nums_swapped be the slice obtained from nums by exchanging the entries at positions i and j. Whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums_swapped) returns r_swapped, we have r = r_swapped.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_8 (nums nums_swapped : Slice Std.I64) (i j : Nat)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hij : i < j) (hj : j < nums.val.length)
      (hswap : nums_swapped.val = swapList nums.val i j) :
      ∀ r r_swapped, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_swapped = ok r_swapped →
        r = r_swapped := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums nums_swapped : Slice Std.I64) (i j : Nat)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hij : i < j) (hj : j < nums.val.length)
        (hswap : nums_swapped.val = swapList nums.val i j), ∀ r r_swapped, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_swapped = ok r_swapped →
          r = r_swapped) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums, so len(nums_appended) = len(nums)+1, nums_appended[k] = nums[k] for 0 <= k < len(nums), and nums_appended[len(nums)] = x. Whenever has_trailing_zeros(nums) returns r and has_trailing_zeros(nums_appended) returns r_appended, we have r = r_appended.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, and x is an odd integer with 1 <= x <= 100. -/
  theorem spec_9 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hx_odd : OddInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r = r_appended := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hx_odd : OddInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r = r_appended) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums. Whenever has_trailing_zeros(nums) returns true and has_trailing_zeros(nums_appended) returns r_appended, we have r_appended = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, and x is an integer with 1 <= x <= 100. -/
  theorem spec_10 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok true →
        Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r_appended = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok true →
          Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r_appended = true) := by
    sorry

  /-- Let nums_appended be the slice obtained by appending x to nums. Whenever has_trailing_zeros(nums_appended) returns r_appended, we have r_appended = true.
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 99, for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100, exactly one index i has nums[i] even, and x is an even integer with 1 <= x <= 100. -/
  theorem spec_11 (nums nums_appended : Slice Std.I64) (x : Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
      (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
      (hexactly : ∃ i, i < nums.val.length ∧ EvenInt (item nums i) ∧
        ∀ k, k < nums.val.length → EvenInt (item nums k) → k = i)
      (hx_even : EvenInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
      (happ : nums_appended.val = nums.val ++ [x]) :
      ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
        r_appended = true := by
    intro r_appended hr
    -- length facts
    have hlenapp : nums_appended.val.length = nums.val.length + 1 := by
      rw [happ]; simp
    -- length bound
    have hbound : nums_appended.val.length ≤
        Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
      have hc : (4294967295 : Nat) = Aeneas.Std.UScalar.cMax Aeneas.Std.UScalarTy.Usize := by
        rfl
      omega
    -- relate item nums k with the value of the k-th entry of nums, for k < len
    have hitemval : ∀ k, k < nums.val.length →
        ((nums.val[k]!).val : Int) = item nums k := by
      intro k hk
      unfold item
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl
    -- hrange for the appended slice
    have hrange_app : ∀ k, k < nums_appended.val.length →
        1 ≤ (nums_appended.val[k]!).val := by
      intro k hk
      rw [hlenapp] at hk
      by_cases hlt : k < nums.val.length
      · -- within the left part
        have heq : nums_appended.val[k]! = nums.val[k]! := by
          rw [happ]
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_append_left hlt]
        rw [heq]
        have hrk := hrange k hlt
        have := hitemval k hlt
        have : (1 : Int) ≤ ((nums.val[k]!).val : Int) := by
          rw [this]; exact hrk.1
        exact_mod_cast this
      · -- the last entry, k = len(nums) = index of x
        have hkeq : k = nums.val.length := by omega
        have heq : nums_appended.val[k]! = x := by
          rw [happ]
          rw [List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_append]
          have hnot : ¬ (k < nums.val.length) := hlt
          rw [if_neg hnot]
          rw [show k - nums.val.length = 0 by omega]
          rfl
        rw [heq]
        exact hx1
    -- count of even entries is at least 2
    have h2 : 2 ≤ Aegis.HasTrailingZeros.Aux.evenValCount nums_appended 0
        nums_appended.val.length := by
      rw [Aegis.HasTrailingZeros.Aux.evenValCount_eq_countP]
      -- drop 0 and take length gives the whole list
      have hdrop : nums_appended.val.drop 0 = nums_appended.val := List.drop_zero
      have htake : (nums_appended.val.drop 0).take nums_appended.val.length
          = nums_appended.val := by
        rw [hdrop, List.take_length]
      rw [htake]
      -- countP over the appended list
      rw [happ, List.countP_append]
      -- countP on [x] is 1 since x is even
      have hxeven : x.val % 2 = 0 := by
        obtain ⟨c, hc⟩ := hx_even
        -- x.val = 2 * c with c : Int; so x.val is even as Nat
        have : (x.val : Int) = 2 * c := hc
        have hmod : (x.val : Int) % 2 = 0 := by omega
        omega
      have hcountx : ([x]).countP (fun v => v.val % 2 = 0) = 1 := by
        simp [List.countP_singleton, hxeven]
      rw [hcountx]
      -- countP on nums.val is at least 1: there is an even entry
      obtain ⟨i0, hi0lt, hi0even, _⟩ := hexactly
      have hi0val : (nums.val[i0]!).val % 2 = 0 := by
        have hiv := hitemval i0 hi0lt
        obtain ⟨c, hc⟩ := hi0even
        -- item nums i0 = 2 * c, and item = (nums.val[i0]!).val cast to Int
        have : ((nums.val[i0]!).val : Int) = 2 * c := by rw [hiv]; exact hc
        have hmod : ((nums.val[i0]!).val : Int) % 2 = 0 := by omega
        omega
      have hge1 : 0 < nums.val.countP (fun v => v.val % 2 = 0) := by
        rw [List.countP_pos_iff]
        refine ⟨nums.val[i0], List.getElem_mem hi0lt, ?_⟩
        have heq : nums.val[i0] = nums.val[i0]! :=
          List.Inhabited_getElem_eq_getElem! nums.val i0 hi0lt
        rw [heq]; exact decide_eq_true_eq.mpr hi0val
      omega
    -- apply the value characterization
    have hres := Aegis.HasTrailingZeros.Aux.has_trailing_zeros_ge_two
      nums_appended hrange_app hbound h2
    rw [hres] at hr
    simpa using hr.symm

  theorem spec_11_neg :
      ¬ (∀ (nums nums_appended : Slice Std.I64) (x : Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 99)
        (hrange : ∀ k, k < nums.val.length → 1 ≤ item nums k ∧ item nums k ≤ 100)
        (hexactly : ∃ i, i < nums.val.length ∧ EvenInt (item nums i) ∧
          ∀ k, k < nums.val.length → EvenInt (item nums k) → k = i)
        (hx_even : EvenInt x.val) (hx1 : 1 ≤ x.val) (hx100 : x.val ≤ 100)
        (happ : nums_appended.val = nums.val ++ [x]), ∀ r_appended, Aegis.HasTrailingZeros.has_trailing_zeros nums_appended = ok r_appended →
          r_appended = true) := by
    sorry

  /-- Whenever has_trailing_zeros(nums) returns false, for every pair of distinct indices i and j with 0 <= i < j < len(nums), the bitwise OR of nums[i] and nums[j] is odd (equivalently, has no trailing zero).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false →
        ∀ i j, i < j → j < nums.val.length →
          OddInt (bor (item nums i) (item nums j)) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
        (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100), ∀ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r → r = false →
          ∀ i j, i < j → j < nums.val.length →
            OddInt (bor (item nums i) (item nums j))) := by
    sorry

  end AegisSpec.HasTrailingZeros
