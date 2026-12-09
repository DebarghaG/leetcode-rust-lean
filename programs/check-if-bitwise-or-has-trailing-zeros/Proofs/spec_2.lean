import Aegis.HasTrailingZeros.Code.Funs
import Aeneas

/-
Proof of `spec_2` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.AeneasOps

open Aeneas Aeneas.Std Result

namespace Aeneas.Std

theorem iscalar_coe_ofIntCore {ty : IScalarTy} (hpos : 0 < ty.numBits) (x : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    ((IScalar.ofIntCore x h) : Int) = x := by
  show IScalar.val _ = x
  unfold IScalar.val IScalar.ofIntCore
  show ((BitVec.ofInt ty.numBits x).toInt) = x
  exact BitVec.toInt_ofInt_eq_self hpos h.1 h.2

/-- If the scalar value is in range, `tryMk` returns `ok`. -/
theorem iscalar_tryMk_eq_ok_of_bounds {ty : IScalarTy} (x : ℤ)
    (hb : IScalar.check_bounds ty x = true) :
    IScalar.tryMk ty x = ok (IScalar.ofIntCore x (by
      simp only [IScalar.check_bounds, decide_eq_true_eq] at hb
      exact hb)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [hb, dif_pos]
  rfl

theorem uscalar_tryMk_eq_ok_of_bounds {ty : UScalarTy} (x : ℕ)
    (hb : UScalar.check_bounds ty x = true) :
    UScalar.tryMk ty x = ok (UScalar.ofNatCore x (by
      simp only [UScalar.check_bounds, decide_eq_true_eq] at hb
      exact hb)) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [hb, dif_pos]
  rfl

/-- The integer-modulo operation with divisor `2` always succeeds. -/
theorem i64_mod_two_eq_ok (a : Std.I64) :
    ∃ v, a % 2#i64 = ok v := by
  unfold HMod.hMod instHModIScalarResult IScalar.rem
  simp only [dif_pos]
  exact ⟨_, rfl⟩

/-- Integer addition succeeds when the result is in range. -/
theorem i64_add_eq_ok (a : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ (a : Int) + (1 : Int))
    (h2 : (a : Int) + (1 : Int) < 2 ^ (64 - 1)) :
    ∃ v, a + 1#i64 = ok v := by
  have hb : IScalar.check_bounds IScalarTy.I64 ((a : Int) + (1 : Int)) = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  refine ⟨IScalar.ofIntCore ((a : Int) + (1 : Int)) (by
    simp only [IScalar.check_bounds, decide_eq_true_eq] at hb; exact hb), ?_⟩
  show Aeneas.Std.instHAddIScalarResult.hAdd a (1#i64) = ok _
  show Aeneas.Std.IScalar.add a (1#i64) = ok _
  unfold Aeneas.Std.IScalar.add
  exact iscalar_tryMk_eq_ok_of_bounds _ hb

/-- Integer addition succeeds when the result is in range, with the explicit
    value of the produced scalar. -/
theorem i64_add_eq_ok_coe (a : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ (a : Int) + (1 : Int))
    (h2 : (a : Int) + (1 : Int) < 2 ^ (64 - 1)) :
    ∃ v, a + 1#i64 = ok v ∧ ((v : Int) = (a : Int) + 1) := by
  have hb : IScalar.check_bounds IScalarTy.I64 ((a : Int) + (1 : Int)) = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  refine ⟨IScalar.ofIntCore ((a : Int) + (1 : Int)) (by
    simp only [IScalar.check_bounds, decide_eq_true_eq] at hb; exact hb), ?_, ?_⟩
  · show Aeneas.Std.instHAddIScalarResult.hAdd a (1#i64) = ok _
    show Aeneas.Std.IScalar.add a (1#i64) = ok _
    unfold Aeneas.Std.IScalar.add
    exact iscalar_tryMk_eq_ok_of_bounds _ hb
  · exact iscalar_coe_ofIntCore
      (by rw [show IScalarTy.I64.numBits = 64 from rfl]; norm_num)
      ((a : Int) + 1)
      (by rw [show IScalarTy.I64.numBits = 64 from rfl]; exact ⟨h1, h2⟩)

/-- Usize addition succeeds when the result is in range. -/
theorem usize_add_eq_ok (a : Std.Usize)
    (h : ((a : Nat) + (1 : Nat)) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v, a + 1#usize = ok v := by
  have hb : UScalar.check_bounds UScalarTy.Usize ((a : Nat) + (1 : Nat)) = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]
    exact h
  refine ⟨UScalar.ofNatCore ((a : Nat) + (1 : Nat)) (by
    simp only [UScalar.check_bounds, decide_eq_true_eq] at hb; exact hb), ?_⟩
  show Aeneas.Std.instHAddUScalarResult.hAdd a (1#usize) = ok _
  show Aeneas.Std.UScalar.add a (1#usize) = ok _
  unfold Aeneas.Std.UScalar.add
  exact uscalar_tryMk_eq_ok_of_bounds _ hb

/-- Usize addition succeeds when the result is in range, with the explicit
    value of the produced scalar. -/
theorem usize_add_eq_ok_coe (a : Std.Usize)
    (h : ((a : Nat) + (1 : Nat)) < 2 ^ UScalarTy.Usize.numBits) :
    ∃ v, a + 1#usize = ok v ∧ ((v : Nat) = (a : Nat) + 1) := by
  have hb : UScalar.check_bounds UScalarTy.Usize ((a : Nat) + (1 : Nat)) = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]
    exact h
  refine ⟨UScalar.ofNatCore ((a : Nat) + (1 : Nat)) (by
    simp only [UScalar.check_bounds, decide_eq_true_eq] at hb; exact hb), ?_, ?_⟩
  · show Aeneas.Std.instHAddUScalarResult.hAdd a (1#usize) = ok _
    show Aeneas.Std.UScalar.add a (1#usize) = ok _
    unfold Aeneas.Std.UScalar.add
    exact uscalar_tryMk_eq_ok_of_bounds _ hb
  · show (UScalar.ofNatCore ((a : Nat) + (1 : Nat)) _ : Nat) = (a : Nat) + 1
    rfl

example : UScalarTy.Usize.numBits = System.Platform.numBits := by rfl

end Aeneas.Std

end -- Aegis.HasTrailingZeros.AeneasOps

open Aeneas Aeneas.Std Result



theorem index_usize_eq_ok (v : Slice Std.I64) (i : Std.Usize) (h : (i:Nat) < v.val.length) :
    v.index_usize i = ok (v.val[(i:Nat)]) := by
  unfold Aeneas.Std.Slice.index_usize
  match hv : v[i]? with
  | some x =>
    have hx : x = v.val[(i:Nat)] :=
      ((List.getElem_eq_iff (l := v.val) (i := (i:Nat)) h).mpr hv).symm
    rw [hx]
  | none => exact absurd hv (by simp [h])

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

  -- Unfolding lemma for the Aeneas `loop` combinator used in the generated code.
  theorem loop_step {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) :
      Aeneas.Std.loop body x =
        (do let r ← body x;
            match r with
            | ControlFlow.cont x' => Aeneas.Std.loop body x'
            | ControlFlow.done x => ok x) := by
    rw [Aeneas.Std.loop]
    rfl

  /-- For every valid nums, the function returns a result r and does not fail (no panic, no out-of-bounds access, and no arithmetic or bitwise-operation overflow).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r := by
    -- the loop body, as a function on the state
    set body : (Std.I64 × Std.Usize) → Result (ControlFlow (Std.I64 × Std.Usize) Std.I64) :=
      fun x => match x with
        | (even_count1, i1) => Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums even_count1 i1
      with hbody
    -- reduction of the loop body when the index is in bounds: it produces a
    -- `cont` continuation with some next state
    have body_red : ∀ (ec : Std.I64) (i : Std.Usize),
        (i : Int) < nums.val.length → (0 : Int) ≤ ec → (ec : Int) ≤ 100 →
        ∃ ns, body (ec, i) = ok (ControlFlow.cont ns) ∧ (0 : Int) ≤ ns.1 ∧
          (ns.1 : Int) ≤ ec + 1 ∧ (ns.2 : Nat) = (i : Nat) + 1 := by
      intro ec i hi hec0 hec100
      have hilt : (i : Nat) < nums.val.length := by exact_mod_cast hi
      have hifc : i < nums.len := by
        simpa using hilt
      have hidx : Slice.index_usize nums i = ok (nums.val[(i:Nat)]) :=
        index_usize_eq_ok nums i hilt
      obtain ⟨v1, hv1⟩ := Aeneas.Std.i64_mod_two_eq_ok (nums.val[(i:Nat)])
      -- the next index value
      have hi1 : ((i : Nat) + 1) < 2 ^ UScalarTy.Usize.numBits := by
        have hi_lt : (i : Nat) < nums.val.length := hilt
        have hle : nums.val.length ≤ 100 := hlen'
        have hi100 : (i : Nat) < 100 := lt_of_lt_of_le hi_lt hle
        have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        have h32 : 32 ≤ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> omega
        rw [hbits]
        have : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
        omega
      obtain ⟨v3, hv3, hv3coe⟩ := Aeneas.Std.usize_add_eq_ok_coe i hi1
      have hbnd : (-2 : Int) ^ (64 - 1) ≤ ec + 1 ∧ ec + 1 < (2 : Int) ^ (64 - 1) := by
        constructor
        · norm_num; omega
        · norm_num; omega
      by_cases hc : (v1 = 0#i64)
      · -- even: ec increments
        have hbnd64 : (-2 : Int) ^ (64 - 1) ≤ (ec : Int) + 1 ∧
            (ec : Int) + 1 < (2 : Int) ^ (64 - 1) := hbnd
        obtain ⟨v2, hv2, hv2coe⟩ := Aeneas.Std.i64_add_eq_ok_coe ec hbnd64.1 hbnd64.2
        refine ⟨(v2, v3), ?_, ?_, ?_, ?_⟩
        · show Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i
            = ok (ControlFlow.cont (v2, v3))
          unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
          rw [if_pos hifc, hidx]
          simp only [Aeneas.Std.bind_ok]
          rw [hv1]
          simp only [Aeneas.Std.bind_ok]
          rw [if_pos hc, hv2]
          simp only [Aeneas.Std.bind_ok]
          rw [hv3]
          simp only [Aeneas.Std.bind_ok]
        · -- 0 ≤ v2
          rw [hv2coe]; positivity
        · -- v2 ≤ ec + 1
          rw [hv2coe]
        · -- (v3 : Nat) = (i : Nat) + 1
          exact hv3coe
      · -- odd: ec unchanged
        refine ⟨(ec, v3), ?_, ?_, ?_, ?_⟩
        · show Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i
            = ok (ControlFlow.cont (ec, v3))
          unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
          rw [if_pos hifc, hidx]
          simp only [Aeneas.Std.bind_ok]
          rw [hv1]
          simp only [Aeneas.Std.bind_ok]
          rw [if_neg hc]
          simp only [Aeneas.Std.bind_ok]
          rw [hv3]
          simp only [Aeneas.Std.bind_ok]
        · exact hec0
        · linarith
        · exact hv3coe
    -- step equation for the loop when the index is in bounds
    have body_step : ∀ (ec : Std.I64) (i : Std.Usize),
        (i : Int) < nums.val.length → (0 : Int) ≤ ec → (ec : Int) ≤ 100 →
        ∃ ns, Aeneas.Std.loop body (ec, i) = Aeneas.Std.loop body ns ∧
          (0 : Int) ≤ ns.1 ∧ (ns.1 : Int) ≤ ec + 1 ∧
          (ns.2 : Nat) = (i : Nat) + 1 := by
      intro ec i hi hec0 hec100
      obtain ⟨ns, hns, h0, hb, hc⟩ := body_red ec i hi hec0 hec100
      refine ⟨ns, ?_, h0, hb, hc⟩
      rw [loop_step, hns, Std.pure_bind]
    -- termination of the loop, by strong induction on the remaining budget
    have term : ∀ (n : Nat) (ec : Std.I64) (i : Std.Usize),
        (i : Nat) ≤ nums.val.length → nums.val.length ≤ (i : Nat) + n →
        (0 : Int) ≤ ec → (ec : Int) ≤ (i : Nat) →
        ∃ ec', Aeneas.Std.loop body (ec, i) = ok ec' := by
      intro n
      induction n with
      | zero =>
        intro ec i hi hrem hec0 heci
        -- i = len, so the loop terminates immediately
        have hi_eq : (i : Nat) = nums.val.length := le_antisymm hi (by simpa using hrem)
        have hige : nums.len ≤ (i : Nat) := by
          simpa [hi_eq] using le_refl nums.val.length
        refine ⟨ec, ?_⟩
        rw [loop_step]
        have hbody : body (ec, i) = ok (ControlFlow.done ec) := by
          show Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i
            = ok (ControlFlow.done ec)
          unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
          rw [if_neg (by simpa using hige)]
        rw [hbody, Std.pure_bind]
      | succ m ih =>
        intro ec i hi hrem hec0 heci
        by_cases hilt : (i : Nat) < nums.val.length
        · -- in bounds: one step, then recurse with reduced budget
          have hiInt : (i : Int) < (nums.val.length : Int) := by exact_mod_cast hilt
          have hec100 : (ec : Int) ≤ 100 := by
            have hle : (i : Nat) ≤ nums.val.length := hi
            have hl100 : nums.val.length ≤ 100 := hlen'
            have hb2 : (ec : Int) ≤ (i : Nat) := heci
            omega
          obtain ⟨ns, hns, h0, hb, hc⟩ := body_step ec i hiInt hec0 hec100
          have hidx_le : (ns.2 : Nat) ≤ nums.val.length := by
            rw [hc]; exact hilt
          have hrem' : nums.val.length ≤ (ns.2 : Nat) + m := by
            rw [hc]; omega
          have heci' : (ns.1 : Int) ≤ ((ns.2 : Nat) : Int) := by
            rw [hc]; push_cast
            have hb1 : (ns.1 : Int) ≤ ec + 1 := hb
            omega
          obtain ⟨ec', hec'⟩ := ih ns.1 ns.2 hidx_le hrem' h0 heci'
          exact ⟨ec', by rw [hns]; exact hec'⟩
        · -- at or past the end: loop terminates immediately
          have hige : nums.len ≤ (i : Nat) := by
            simpa [not_lt] using hilt
          refine ⟨ec, ?_⟩
          rw [loop_step]
          have hbody : body (ec, i) = ok (ControlFlow.done ec) := by
            show Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i
              = ok (ControlFlow.done ec)
            unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
            rw [if_neg (by simpa using hige)]
          rw [hbody, Std.pure_bind]
    have hlen0 : (0 : Nat) ≤ nums.val.length := Nat.zero_le _
    obtain ⟨ec', hec'⟩ := term nums.val.length 0#i64 0#usize (Nat.zero_le _) (by omega)
      (by norm_num) (by norm_num)
    refine ⟨decide (ec' ≥ 2#i64), ?_⟩
    unfold Aegis.HasTrailingZeros.has_trailing_zeros
    rw [show Aegis.HasTrailingZeros.has_trailing_zeros_loop nums 0#i64 0#usize
          = Aeneas.Std.loop body ((0#i64), (0#usize)) from rfl, hec']
    exact Std.pure_bind ec' fun even_count => ok (decide (even_count ≥ 2#i64))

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
    sorry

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
