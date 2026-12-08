import Aegis.AverageValue.Code.Funs

/-
Proof of `spec_2` (average-value-of-even-numbers-that-are-divisible-by-three).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AverageValue.Code.Helpers

/-!
Helper lemmas for reasoning about the compiled loop of `average_value`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxRecDepth 8000

namespace Aegis.AverageValue

theorem usize_isLt (i : Std.Usize) : i.val < 2 ^ UScalarTy.Usize.numBits :=
  UScalar.hmax i

/-- The number of bits of the `Usize` scalar is at least `11` (it is 32 or 64). -/
theorem usize_numBits_ge : 11 ≤ UScalarTy.Usize.numBits := by
  have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [heq]
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_add_one_eq (i : Std.Usize) :
    (i + 1#usize : Result (UScalar (UScalarTy.Usize))) =
      ofOption (UScalar.tryMkOpt UScalarTy.Usize ((i : ℕ) + 1)) Error.integerOverflow := rfl

theorem usize_add_one (i : Std.Usize) (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar (UScalarTy.Usize))) =
      ok (⟨i.val + 1, hi⟩ : UScalar (UScalarTy.Usize)) := by
  rw [usize_add_one_eq]
  unfold UScalar.tryMkOpt
  have hb : UScalar.check_bounds UScalarTy.Usize ((i : ℕ) + 1) = true := by
    rw [decide_eq_true_eq]
    exact hi
  rw [dif_pos hb]
  rfl

/-- Indexing a slice at an in-bounds index returns `some`. -/
theorem slice_getElem?_eq_some (nums : Slice Std.I64) (i : Std.Usize)
    (h : i < nums.len) : nums[i]? = some (nums[i]) := by
  simp only [Slice.getElem?_Usize_eq]
  exact (List.getElem_eq_iff h).mp rfl

/-- The integer value of an element is in `[1, 1000]`. -/
theorem element_bounds (nums : Slice Std.I64)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (i : Std.Usize) (hi : i < nums.len) :
    1 ≤ (nums[i]).bv.toInt ∧ (nums[i]).bv.toInt ≤ 1000 := by
  have hidx : i.val < nums.val.length := hi
  have key : (nums[i]).bv.toInt = (nums.val.get ⟨i.val, hidx⟩).val := rfl
  exact key ▸ hrange ⟨i.val, hidx⟩

theorem scalar_add_eq (a b : IScalar IScalarTy.I64) :
    (a + b : Result (IScalar IScalarTy.I64)) =
      ofOption (IScalar.tryMkOpt IScalarTy.I64 ((a : ℤ) + (b : ℤ))) Error.integerOverflow := rfl

theorem average_value_loop_eq (nums : Slice Std.I64) (a : Std.I64) (b : Std.I64)
    (c : Std.Usize) :
    Aegis.AverageValue.average_value_loop nums a b c =
      Aeneas.Std.loop
        (fun x => match x with
          | (sum1, count1, i1) => Aegis.AverageValue.average_value_loop.body nums sum1 count1 i1)
        (a, b, c) := by
  rfl

theorem loop_state_eta {α : Type}
    (F : Std.I64 × Std.I64 × Std.Usize → Result (ControlFlow (Std.I64 × Std.I64 × Std.Usize) α))
    (x : Std.I64 × Std.I64 × Std.Usize) :
    Aeneas.Std.loop F x = Aeneas.Std.loop F (x.1, x.2.1, x.2.2) := rfl

/-- One unfolding of the loop as a recursive call. -/
def average_value_step_fun (nums : Slice Std.I64) (st : Std.I64 × Std.I64 × Std.Usize) :
    Result (Std.I64 × Std.I64) := do
  let r ← average_value_loop.body nums st.1 st.2.1 st.2.2
  match r with
    | cont x => average_value_loop nums x.1 x.2.1 x.2.2
    | done x => ok x

-- Probe: unfold body at a concrete state
/-- Explicit form of the loop body. -/
theorem body_eq (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize) :
    average_value_loop.body nums s c i =
      (do
        let i1 := Slice.len nums
        if i < i1
        then
          let x ← Slice.index_usize nums i
          let i2 ← x % 2#i64
          let (sum1, count1) ←
            if i2 = 0#i64
            then
              do
              let i3 ← x % 3#i64
              if i3 = 0#i64
              then
                let sum2 ← s + x
                let count2 ← c + 1#i64
                ok (sum2, count2)
              else ok (s, c)
            else ok (s, c)
          let i3 ← i + 1#usize
          ok (cont (sum1, count1, i3))
        else ok (done (s, c))) := rfl

/-- Scalar addition succeeds (no overflow) when the integer value is in range. -/
theorem scalar_add_ok (a b : IScalar IScalarTy.I64)
    (h1 : -2 ^ 63 ≤ a.bv.toInt + b.bv.toInt)
    (h2 : a.bv.toInt + b.bv.toInt < 2 ^ 63) :
    (a + b : Result (IScalar IScalarTy.I64)) =
      ok (IScalar.ofIntCore (a.bv.toInt + b.bv.toInt)
        ⟨by simpa using h1, by simpa using h2⟩) := by
  rw [scalar_add_eq]
  unfold IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 ((a : ℤ) + (b : ℤ)) = true := by
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  rw [dif_pos hb]
  rfl

/-- Round-trip: the integer value of `ofIntCore v` is `v` when `v` is in range. -/
theorem ofIntCore_toInt (v : ℤ) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) :
    (IScalar.ofIntCore v ⟨by simpa using h1, by simpa using h2⟩ :
      Std.I64).bv.toInt = v := by
  unfold IScalar.ofIntCore IScalar.bv
  -- `IScalarTy.I64.numBits` is definitionally `64`.
  have hklt : (v % 2 ^ 64).toNat < 2 ^ 64 := by
    have h1 : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos v (by norm_num)
    have h0 : (0:ℤ) ≤ v % 2 ^ 64 := Int.emod_nonneg v (by norm_num)
    have hp : (2:ℤ) ^ 64 = 18446744073709551616 := by norm_num
    omega
  show (((⟨(v % 2 ^ 64).toNat, hklt⟩ : BitVec 64)).toInt = v)
  rw [BitVec.toInt]
  have hp64 : (2:ℤ) ^ 64 = 18446744073709551616 := by norm_num
  have hp63 : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
  have hk_cast : (((⟨(v % 2 ^ 64).toNat, hklt⟩ : BitVec 64)).toNat : ℤ) = v % 2 ^ 64 :=
    Int.toNat_of_nonneg (Int.emod_nonneg v (by norm_num))
  -- the underlying nat is `(v % 2^64).toNat` definitionally
  change (if 2 * (v % 2 ^ 64).toNat < 2 ^ 64 then ((v % 2 ^ 64).toNat : ℤ)
      else ((v % 2 ^ 64).toNat : ℤ) - (2 ^ 64 : ℕ)) = v
  by_cases hcase : 2 * (v % 2 ^ 64).toNat < 2 ^ 64
  · rw [if_pos hcase]
    have : ((v % 2 ^ 64).toNat : ℤ) = v := by omega
    exact_mod_cast this
  · rw [if_neg hcase]
    have : ((v % 2 ^ 64).toNat : ℤ) - 2 ^ 64 = v := by omega
    exact_mod_cast this

/-- One step of the body, assuming the index is in bounds and the bounds invariant holds. -/
theorem body_step (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize)
    (hi : i < nums.len)
    (hi64 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hi1000 : i.val ≤ 1000)
    (hx0 : 1 ≤ (nums[i]).bv.toInt) (hx1 : (nums[i]).bv.toInt ≤ 1000)
    (hs0 : 0 ≤ s.bv.toInt) (hsb : s.bv.toInt ≤ (i.val : ℤ) * 1000)
    (hc0 : 0 ≤ c.bv.toInt) (hcb : c.bv.toInt ≤ (i.val : ℤ)) :
    ∃ (sum1 count1 : Std.I64) (i3 : Std.Usize),
      average_value_loop.body nums s c i = ok (cont (sum1, count1, i3)) ∧
      i3.val = i.val + 1 ∧
      0 ≤ sum1.bv.toInt ∧ sum1.bv.toInt ≤ ((i.val : ℤ) + 1) * 1000 ∧
      0 ≤ count1.bv.toInt ∧ count1.bv.toInt ≤ ((i.val : ℤ) + 1) := by
  have hidx : Slice.index_usize nums i = ok (nums[i]) := by
    unfold Slice.index_usize
    rw [slice_getElem?_eq_some nums i hi]
  rw [body_eq]
  have hcond : i < Slice.len nums := hi
  simp only [if_pos hcond]
  simp only [hidx, bind_ok]
  have hmod2 : nums[i] % 2#i64 = ok (⟨nums[i].bv.srem (2#i64).bv⟩ : Std.I64) := rfl
  have hmod3 : nums[i] % 3#i64 = ok (⟨nums[i].bv.srem (3#i64).bv⟩ : Std.I64) := rfl
  rw [hmod2, bind_ok]
  have hi1 : (i + 1#usize : Result (UScalar (UScalarTy.Usize))) =
      ok (⟨i.val + 1, hi64⟩ : UScalar (UScalarTy.Usize)) := usize_add_one i hi64
  have hone : (1#i64 : Std.I64).bv.toInt = 1 := rfl
  by_cases hc2 : (⟨nums[i].bv.srem (2#i64).bv⟩ : Std.I64) = 0#i64
  · -- x % 2 = 0
    rw [if_pos hc2, hmod3, bind_ok]
    by_cases hc3 : (⟨nums[i].bv.srem (3#i64).bv⟩ : Std.I64) = 0#i64
    · -- x % 3 = 0 : qualify
      rw [if_pos hc3]
      have hb1 : -2 ^ 63 ≤ s.bv.toInt + (nums[i]).bv.toInt := by
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      have hb2 : s.bv.toInt + (nums[i]).bv.toInt < 2 ^ 63 := by
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      have hcb1 : -2 ^ 63 ≤ c.bv.toInt + (1#i64 : Std.I64).bv.toInt := by
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [hone]; omega
      have hcb2 : c.bv.toInt + (1#i64 : Std.I64).bv.toInt < 2 ^ 63 := by
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        rw [hone]; omega
      have hsx := scalar_add_ok s (nums[i]) hb1 hb2
      have hcc := scalar_add_ok c (1#i64) hcb1 hcb2
      have keyS := ofIntCore_toInt (s.bv.toInt + (nums[i]).bv.toInt) hb1 hb2
      have keyC := ofIntCore_toInt (c.bv.toInt + (1#i64 : Std.I64).bv.toInt) hcb1 hcb2
      rw [hi1, hsx, hcc]
      simp only [bind_ok]
      refine ⟨_, _, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · -- 0 ≤ sum1
        simp only [keyS]
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      · simp only [keyS]
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      · simp only [keyC]
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      · simp only [keyC]
        have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
    · rw [if_neg hc3, hi1]
      simp only [bind_ok]
      refine ⟨s, c, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · exact hs0
      · have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
        omega
      · exact hc0
      · omega
  · rw [if_neg hc2, hi1]
    simp only [bind_ok]
    refine ⟨s, c, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact hs0
    · have : (2:ℤ) ^ 63 = 9223372036854775808 := by norm_num
      omega
    · exact hc0
    · omega

/-- The bounds invariant carried through the loop state `(s, c, i)`. -/
def LoopInv (nums : Slice Std.I64) (s : Std.I64) (c : Std.I64) (i : Std.Usize) : Prop :=
  0 ≤ s.bv.toInt ∧ s.bv.toInt ≤ (i.val : ℤ) * 1000 ∧
    0 ≤ c.bv.toInt ∧ c.bv.toInt ≤ (i.val : ℤ)

theorem average_value_loop_step (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize) :
    Aegis.AverageValue.average_value_loop nums s c i =
      average_value_step_fun nums (s, c, i) := by
  conv_lhs => rw [average_value_loop_eq]
  rw [Aeneas.Std.loop.eq_1]
  dsimp only [average_value_step_fun]
  simp only [average_value_loop_eq]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The loop terminates and returns `ok (s, c)` whenever the invariant holds and
    `i < nums.len`.  Proved by strong induction on `nums.len - i.val`. -/
theorem average_value_step_fun_body (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize)
    (x : Std.I64 × Std.I64 × Std.Usize)
    (hbody : Aegis.AverageValue.average_value_loop.body nums s c i = ok (cont x)) :
    average_value_step_fun nums (s, c, i) =
      Aegis.AverageValue.average_value_loop nums x.1 x.2.1 x.2.2 := by
  unfold average_value_step_fun
  rw [hbody, bind_ok]

theorem average_value_step_fun_done (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize)
    (x : Std.I64 × Std.I64)
    (hbody : Aegis.AverageValue.average_value_loop.body nums s c i = ok (done x)) :
    average_value_step_fun nums (s, c, i) = ok x := by
  unfold average_value_step_fun
  rw [hbody, bind_ok]

theorem average_value_loop_ok (nums : Slice Std.I64)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_le : nums.val.length ≤ 1000) :
    ∀ (n : ℕ) (s c : Std.I64) (i : Std.Usize),
      i.val + n = nums.len → LoopInv nums s c i →
      ∃ (sum count : Std.I64),
        Aegis.AverageValue.average_value_loop nums s c i = ok (sum, count) ∧
          0 ≤ count.bv.toInt := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s c i hlen inv
    obtain ⟨hs0, hsb, hc0, hcb⟩ := inv
    by_cases hi : i < nums.len
    · -- one iteration, then recurse
      have hin : i.val < nums.val.length := hi
      have hi1 : i.val + 1 ≤ nums.val.length := Nat.succ_le_of_lt hin
      have hi1000 : i.val ≤ 1000 := by omega
      have hi64 : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hle : i.val + 1 ≤ 1000 := le_trans hi1 hlen_le
        have hge : (2:ℕ) ^ 11 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) usize_numBits_ge
        have h11 : (2:ℕ) ^ 11 = 2048 := by norm_num
        omega
      -- element bounds
      obtain ⟨hx0, hx1⟩ := element_bounds nums hrange i hi
      obtain ⟨sum1, count1, i3, hbody, hi3val, hsum0, hsumb, hcount0, hcountb⟩ :=
        body_step nums s c i hi hi64 hi1000 hx0 hx1 hs0 hsb hc0 hcb
      -- recurse with state (sum1, count1, i3)
      have hinv' : LoopInv nums sum1 count1 i3 := by
        refine ⟨hsum0, ?_, hcount0, ?_⟩
        · have : (i3.val : ℤ) = (i.val : ℤ) + 1 := by rw [hi3val]; push_cast; ring
          rw [this]; exact hsumb
        · have : (i3.val : ℤ) = (i.val : ℤ) + 1 := by rw [hi3val]; push_cast; ring
          rw [this]; exact hcountb
      have hi3le : i3.val ≤ nums.len := le_trans (by rw [hi3val]) hi1
      have hmeas : nums.len - i3.val < n := by
        rw [← hlen, hi3val]; omega
      have hrec := ih (nums.len - i3.val) hmeas sum1 count1 i3
        (by omega) hinv'
      obtain ⟨s', c', hloop, hc0'⟩ := hrec
      refine ⟨s', c', ?_, hc0'⟩
      have hstep := average_value_step_fun_body nums s c i (sum1, count1, i3) hbody
      rw [average_value_loop_step, hstep]
      exact hloop
    · -- i ≥ nums.len: loop terminates immediately with done (s, c)
      refine ⟨s, c, ?_, hc0⟩
      have hbody : Aegis.AverageValue.average_value_loop.body nums s c i = ok (done (s, c)) := by
        rw [body_eq]
        simp only [if_neg hi]
      have hstep := average_value_step_fun_done nums s c i (s, c) hbody
      rw [average_value_loop_step, hstep]

/-- The loop starting at `(0, 0, 0)` terminates and returns `ok (sum, count)`,
    with a nonnegative count. -/
theorem average_value_loop_ok_zero (nums : Slice Std.I64)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_le : nums.val.length ≤ 1000) :
    ∃ (sum count : Std.I64),
      Aegis.AverageValue.average_value_loop nums 0#i64 0#i64 0#usize = ok (sum, count) ∧
        0 ≤ count.bv.toInt := by
  apply average_value_loop_ok nums hrange hlen_le nums.val.length 0#i64 0#i64 0#usize
  · simp
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Scalar division on `I64` is total whenever the divisor is a nonnegative integer
    value (the only failure cases are division by zero, and the unique `min / -1`
    overflow, both excluded here). -/
theorem scalar_div_ok (x y : Std.I64) (hy : 0 ≤ y.bv.toInt) (hy0 : y.bv.toInt ≠ 0) :
    ∃ r : Std.I64, x / y = ok r := by
  have hyne : (y : ℤ) ≠ 0 := by exact_mod_cast hy0
  -- unfold the scalar division instance
  show ∃ r, IScalar.div x y = ok r
  unfold IScalar.div
  have hynz : ((y : ℤ) != 0) = true := by
    have h1 : ((y : ℤ) != 0) = !decide ((y : ℤ) = 0) := rfl
    rw [h1, Bool.not_eq_true', decide_eq_false_iff_not]
    exact hyne
  rw [if_pos hynz]
  -- the overflow branch requires x = min ∧ y = -1, impossible since y ≥ 0
  have hyto : (y : ℤ) = y.bv.toInt := rfl
  have hyv1 : ¬ ((y : ℤ) = -1) := by rw [hyto]; omega
  have hnot : ¬ (decide ((x : ℤ) = IScalar.min (IScalarTy.I64)) &&
      decide ((y : ℤ) = -1)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    push_neg
    intro _
    exact hyv1
  rw [if_pos hnot]
  exact ⟨_, rfl⟩

/-- The whole function `average_value` returns `ok r` for some result `r`. -/
theorem average_value_ok (nums : Slice Std.I64)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_le : nums.val.length ≤ 1000) :
    ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r := by
  obtain ⟨sum, count, hloop, hcount0⟩ := average_value_loop_ok_zero nums hrange hlen_le
  -- `average_value nums` reduces to an `if` on `count`
  have hval : Aegis.AverageValue.average_value nums =
      (if count = 0#i64 then ok 0#i64 else sum / count) := by
    unfold Aegis.AverageValue.average_value
    rw [hloop, bind_ok]
    rfl
  rcases eq_or_ne count (0#i64) with hc | hc
  · exact ⟨0#i64, by rw [hval, if_pos hc]⟩
  · obtain ⟨r, hr⟩ := scalar_div_ok sum count hcount0 (by
      intro hzero
      apply hc
      have hb : count.bv = (0#i64 : Std.I64).bv := by
        rw [← BitVec.toInt_inj]
        show count.bv.toInt = (0#i64 : Std.I64).bv.toInt
        rw [hzero]; rfl
      cases count
      congr 1)
    exact ⟨r, by rw [hval, if_neg hc]; exact hr⟩

end Aegis.AverageValue

end -- Aegis.AverageValue.Code.Helpers

/-!
# Specifications of `Aegis.AverageValue.average_value`

LeetCode problem `average-value-of-even-numbers-that-are-divisible-by-three`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AverageValue

def Qualifies (x : Std.I64) : Prop := x.val % 2 = 0 ∧ x.val % 3 = 0

instance instDecidableQualifies (x : Std.I64) : Decidable (Qualifies x) := by
  unfold Qualifies
  infer_instance

def qualifyingList (nums : Slice Std.I64) : List Std.I64 :=
  nums.val.filter (fun x => decide (Qualifies x))

def qualifyingCount (nums : Slice Std.I64) : Nat :=
  (qualifyingList nums).length

def qualifyingSum (nums : Slice Std.I64) : Int :=
  ((qualifyingList nums).map (fun x => x.val)).sum

def totalSum (nums : Slice Std.I64) : Int :=
  (nums.val.map (fun x => x.val)).sum

/-- The function returns a result r and does not fail. Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and let S be the sum of nums[i] over exactly those indices. If C = 0 then r = 0. If C > 0 then r = floor(S / C), i.e. the greatest integer not exceeding the exact average of those C values.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (qualifyingCount nums = 0 → r.val = 0) ∧
      (0 < qualifyingCount nums →
        r.val = qualifyingSum nums / (qualifyingCount nums : Int)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (qualifyingCount nums = 0 → r.val = 0) ∧
      (0 < qualifyingCount nums →
        r.val = qualifyingSum nums / (qualifyingCount nums : Int))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r and does not fail (no panic, out-of-bounds access, or arithmetic overflow).
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r :=
  Aegis.AverageValue.average_value_ok nums hrange hlen_le



theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r <= 1000.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      0 ≤ r.val ∧ r.val ≤ 1000 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      0 ≤ r.val ∧ r.val ≤ 1000) := by
  sorry

/-- The function returns a result r and r = 0 if and only if there is no index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (r.val = 0 ↔ qualifyingCount nums = 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (r.val = 0 ↔ qualifyingCount nums = 0)) := by
  sorry

/-- Whenever the function returns a result r, either r = 0 or r >= 6; equivalently, r is never an integer from 1 through 5.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      r.val = 0 ∨ 6 ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∀ r : Std.I64, Aegis.AverageValue.average_value nums = ok r →
      r.val = 0 ∨ 6 ≤ r.val) := by
  sorry

/-- Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. If C > 0, let m be the minimum and M the maximum of the set { nums[i] | 0 <= i < len(nums), nums[i] is even and divisible by 3 }. Then the function returns a result r and m <= r <= M.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) (m M : Int)
    (hm_lb : ∀ x ∈ qualifyingList nums, m ≤ x.val)
    (hm_attained : ∃ x ∈ qualifyingList nums, x.val = m)
    (hM_ub : ∀ x ∈ qualifyingList nums, x.val ≤ M)
    (hM_attained : ∃ x ∈ qualifyingList nums, x.val = M) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧ m ≤ r.val ∧ r.val ≤ M := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) (m M : Int)
    (hm_lb : ∀ x ∈ qualifyingList nums, m ≤ x.val)
    (hm_attained : ∃ x ∈ qualifyingList nums, x.val = m)
    (hM_ub : ∀ x ∈ qualifyingList nums, x.val ≤ M)
    (hM_attained : ∃ x ∈ qualifyingList nums, x.val = M), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧ m ≤ r.val ∧ r.val ≤ M) := by
  sorry

/-- Let C be the number of indices i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and let S be the sum of nums[i] over exactly those indices. If C > 0, the function returns a result r and there exists an integer t with 0 <= t < C such that S = r*C + t.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ t : Int,
        0 ≤ t ∧ t < (qualifyingCount nums : Int) ∧
          qualifyingSum nums = r.val * (qualifyingCount nums : Int) + t := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hC : 0 < qualifyingCount nums), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ t : Int,
        0 ≤ t ∧ t < (qualifyingCount nums : Int) ∧
          qualifyingSum nums = r.val * (qualifyingCount nums : Int) + t) := by
  sorry

/-- Let r be the result of the function on nums. For every slice nums' that is a permutation (reordering) of nums, the function returns a result r' on nums' and r' = r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, and for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (nums' : Slice Std.I64), nums'.val.Perm nums.val →
        ∃ r' : Std.I64, Aegis.AverageValue.average_value nums' = ok r' ∧ r' = r := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (nums' : Slice Std.I64), nums'.val.Perm nums.val →
        ∃ r' : Std.I64, Aegis.AverageValue.average_value nums' = ok r' ∧ r' = r) := by
  sorry

/-- For every index j with 0 <= j < len(nums) such that nums[j] is not even or not divisible by 3, let nums' be the slice obtained from nums by deleting the entry at index j. Then the function returns results r on nums and r' on nums', and r' = r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and len(nums) >= 2. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_two : 2 ≤ nums.val.length) :
    ∀ (j : Fin nums.val.length), ¬ Qualifies (nums.val.get j) →
      ∀ (nums' : Slice Std.I64), nums'.val = nums.val.eraseIdx j.1 →
        ∃ r : Std.I64, ∃ r' : Std.I64,
          Aegis.AverageValue.average_value nums = ok r ∧
          Aegis.AverageValue.average_value nums' = ok r' ∧ r'.val = r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_two : 2 ≤ nums.val.length), ∀ (j : Fin nums.val.length), ¬ Qualifies (nums.val.get j) →
      ∀ (nums' : Slice Std.I64), nums'.val = nums.val.eraseIdx j.1 →
        ∃ r : Std.I64, ∃ r' : Std.I64,
          Aegis.AverageValue.average_value nums = ok r ∧
          Aegis.AverageValue.average_value nums' = ok r' ∧ r'.val = r.val) := by
  sorry

/-- The function returns a result r and r = floor((sum of all nums[i] for 0 <= i < len(nums)) / len(nums)).
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and for every integer i with 0 <= i < len(nums), nums[i] is even and divisible by 3. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hall : ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      r.val = totalSum nums / (nums.val.length : Int) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hall : ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      r.val = totalSum nums / (nums.val.length : Int)) := by
  sorry

/-- The function returns a result r and r = nums[j], where j is that unique qualifying index.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there is exactly one index j with 0 <= j < len(nums) such that nums[j] is even and divisible by 3. -/
theorem spec_11 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (huniq : ∃ (j : Fin nums.val.length),
      Qualifies (nums.val.get j) ∧
        ∀ (k : Fin nums.val.length), Qualifies (nums.val.get k) → k = j) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (j : Fin nums.val.length), Qualifies (nums.val.get j) →
        r.val = (nums.val.get j).val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (huniq : ∃ (j : Fin nums.val.length),
      Qualifies (nums.val.get j) ∧
        ∀ (k : Fin nums.val.length), Qualifies (nums.val.get k) → k = j), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ (j : Fin nums.val.length), Qualifies (nums.val.get j) →
        r.val = (nums.val.get j).val) := by
  sorry

/-- The function returns a result r and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3 and nums[i] >= r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. -/
theorem spec_12 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i) ∧ r.val ≤ (nums.val.get i).val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i) ∧ r.val ≤ (nums.val.get i).val) := by
  sorry

/-- The function returns a result r and there exists an index j with 0 <= j < len(nums) such that nums[j] is even and divisible by 3 and nums[j] <= r.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and there exists an index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3. -/
theorem spec_13 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (j : Fin nums.val.length), Qualifies (nums.val.get j) ∧ (nums.val.get j).val ≤ r.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i)), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∃ (j : Fin nums.val.length), Qualifies (nums.val.get j) ∧ (nums.val.get j).val ≤ r.val) := by
  sorry

/-- The function returns a result r and: if nums[0] is even and divisible by 3 then r = nums[0]; otherwise r = 0.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, and len(nums) = 1. -/
theorem spec_14 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_one : nums.val.length = 1) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (Qualifies (nums.val.get ⟨0, by omega⟩) →
        r.val = (nums.val.get ⟨0, by omega⟩).val) ∧
      (¬ Qualifies (nums.val.get ⟨0, by omega⟩) → r.val = 0) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hlen_one : nums.val.length = 1), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      (Qualifies (nums.val.get ⟨0, by omega⟩) →
        r.val = (nums.val.get ⟨0, by omega⟩).val) ∧
      (¬ Qualifies (nums.val.get ⟨0, by omega⟩) → r.val = 0)) := by
  sorry

/-- The function returns a result r and r = v.
  Preconditions: nums is a slice of 64-bit signed integers with 1 <= len(nums) <= 1000, for every integer i with 0 <= i < len(nums), 1 <= nums[i] <= 1000, there exists at least one index i with 0 <= i < len(nums) such that nums[i] is even and divisible by 3, and there exists an integer v such that for every index i with 0 <= i < len(nums) satisfying that nums[i] is even and divisible by 3, nums[i] = v. -/
theorem spec_15 (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i))
    (hv : ∃ v : Int,
      ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) :
    ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ v : Int,
        (∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) →
          r.val = v := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_pos : 1 ≤ nums.val.length) (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hex : ∃ (i : Fin nums.val.length), Qualifies (nums.val.get i))
    (hv : ∃ v : Int,
      ∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v), ∃ r : Std.I64,
      Aegis.AverageValue.average_value nums = ok r ∧
      ∀ v : Int,
        (∀ (i : Fin nums.val.length), Qualifies (nums.val.get i) → (nums.val.get i).val = v) →
          r.val = v) := by
  sorry

end AegisSpec.AverageValue
