import Aegis.AverageValue.Code.Funs
import Aeneas

/-
Proof of `spec_10` (average-value-of-even-numbers-that-are-divisible-by-three).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AverageValue.Helpers

-- HELPER LEMMAS FOR `Aegis.AverageValue.average_value`

open Aeneas Aeneas.Std Result Aegis.AverageValue

namespace Aegis.AverageValue.Helpers

theorem cond2 : ((2#i64 : Aeneas.Std.I64).val != 0) = true := by decide
theorem cond3 : ((3#i64 : Aeneas.Std.I64).val != 0) = true := by decide

theorem mod2 (x : Aeneas.Std.I64) (h : x.val % 2 = 0) :
    x % 2#i64 = Aeneas.Std.Result.ok 0#i64 := by
  show x.rem (2#i64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [show ((2#i64 : Aeneas.Std.I64).val != 0) = true from by decide]
  simp only [if_true]
  congr 1
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  have hdvd : ((2#i64 : Aeneas.Std.I64).bv).toInt ∣ x.bv.toInt := by
    have h2 : ((2#i64 : Aeneas.Std.I64).bv).toInt = 2 := by decide
    have hx : x.bv.toInt = x.val := by rfl
    rw [h2, hx]; omega
  exact BitVec.srem_zero_of_dvd hdvd

theorem mod3 (x : Aeneas.Std.I64) (h : x.val % 3 = 0) :
    x % 3#i64 = Aeneas.Std.Result.ok 0#i64 := by
  show x.rem (3#i64) = _
  unfold Aeneas.Std.IScalar.rem
  rw [show ((3#i64 : Aeneas.Std.I64).val != 0) = true from by decide]
  simp only [if_true]
  congr 1
  apply Aeneas.Std.I64.bv_eq_imp_eq_iff.mpr
  have hdvd : ((3#i64 : Aeneas.Std.I64).bv).toInt ∣ x.bv.toInt := by
    have h3 : ((3#i64 : Aeneas.Std.I64).bv).toInt = 3 := by decide
    have hx : x.bv.toInt = x.val := by rfl
    rw [h3, hx]; omega
  exact BitVec.srem_zero_of_dvd hdvd

theorem ofIntCore_val (a : Int)
    (h : -2^(IScalarTy.I64.numBits-1) ≤ a ∧ a < 2^(IScalarTy.I64.numBits-1)) :
    (Aeneas.Std.IScalar.ofIntCore a h).val = a := by
  simp

theorem index_usize_ok (nums : Slice Std.I64) (i : Std.Usize) (h : i.val < nums.val.length) :
    nums.index_usize i = ok (nums.val.get ⟨i.val, h⟩) := by
  unfold Aeneas.Std.Slice.index_usize
  rcases hget : nums.val[i.val]? with _ | x
  · rw [List.getElem?_eq_none_iff] at hget
    exact absurd hget (Nat.not_le.mpr h)
  · rw [List.getElem?_eq_getElem] at hget
    simp only [Option.some.injEq] at hget
    simp only []
    congr 1
    exact hget.symm

theorem usize_add_one (i : Std.Usize) (h : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits) :
    (i + 1#usize) = ok (⟨i.val + 1, h⟩ : Aeneas.Std.UScalar UScalarTy.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hcheck : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (i.val + (1#usize).val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simpa using h
  rw [dif_pos hcheck]
  rfl

theorem i64_add_ok (a b : Std.I64)
    (ha0 : 0 ≤ a.val) (hb0 : 0 ≤ b.val) (hab : a.val + b.val < 2^63) :
    a + b = ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val)
      (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
          rw [hb64]; constructor <;> omega)) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hcheck : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
    rw [hb64]
    rw [decide_eq_true_eq]
    constructor
    · show (-2:ℤ)^(64-1) ≤ a.val + b.val
      have : (-2:ℤ)^(64-1) = -(2^63) := by norm_num
      rw [this]; omega
    · show a.val + b.val < (2:ℤ)^(64-1)
      have : (2:ℤ)^(64-1) = 2^63 := by norm_num
      rw [this]; omega
  rw [dif_pos hcheck]
  rfl

theorem body_eq (nums : Slice Std.I64) (sum count : Std.I64) (i : Std.Usize)
    (hib : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits)
    (hi : i.val < nums.val.length)
    (hxpos : 0 ≤ (nums.val.get ⟨i.val, hi⟩).val)
    (hx2 : (nums.val.get ⟨i.val, hi⟩).val % 2 = 0)
    (hx3 : (nums.val.get ⟨i.val, hi⟩).val % 3 = 0)
    (hs0 : 0 ≤ sum.val) (hc0 : 0 ≤ count.val)
    (hsum : sum.val + (nums.val.get ⟨i.val, hi⟩).val < 2^63)
    (hcount : count.val + 1 < 2^63) :
    average_value_loop.body nums sum count i =
      ok (ControlFlow.cont (Aeneas.Std.IScalar.ofIntCore (sum.val + (nums.val.get ⟨i.val, hi⟩).val)
          (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
              rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
              constructor <;> rw [e] <;> omega),
        Aeneas.Std.IScalar.ofIntCore (count.val + 1)
          (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
              rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
              constructor <;> rw [e] <;> omega),
        (⟨i.val + 1, hib⟩ : Aeneas.Std.UScalar UScalarTy.Usize))) := by
  unfold average_value_loop.body
  simp only []
  have hi' : i < nums.len := hi
  rw [if_pos hi']
  rw [index_usize_ok nums i hi]
  simp only [bind_ok]
  rw [mod2 _ hx2]
  simp only [bind_ok, if_true]
  rw [mod3 _ hx3]
  simp only [bind_ok, if_true]
  rw [i64_add_ok sum (nums.val.get ⟨i.val, hi⟩) hs0 hxpos hsum]
  rw [i64_add_ok count 1#i64 hc0 (by decide) hcount]
  rw [usize_add_one i hib]
  simp only [bind_ok]
  congr 1

/-- Suffix sum of vals from index `k` to the end. -/
def suffixSumVal (nums : Slice Std.I64) (k : Nat) : Int :=
  ((nums.val.drop k).map (fun x => x.val)).sum

theorem suffixSumRec (nums : Slice Std.I64) (k : Nat) (hk : k < nums.val.length) :
    suffixSumVal nums k =
      (nums.val.get ⟨k, hk⟩).val + suffixSumVal nums (k + 1) := by
  unfold suffixSumVal
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]
  congr 1

theorem loop_step_cont (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize)
    (s' c' : Std.I64) (i' : Std.Usize)
    (hb : average_value_loop.body nums s c i = ok (ControlFlow.cont (s', c', i'))) :
    average_value_loop nums s c i = average_value_loop nums s' c' i' := by
  conv_lhs => unfold average_value_loop Aeneas.Std.loop
  simp only [bind_ok]
  rw [hb]
  simp only [bind_ok]
  rfl

theorem loop_step_done (nums : Slice Std.I64) (s c : Std.I64) (i : Std.Usize)
    (hb : average_value_loop.body nums s c i = ok (ControlFlow.done (s, c))) :
    average_value_loop nums s c i = ok (s, c) := by
  conv_lhs => unfold average_value_loop Aeneas.Std.loop
  simp only [bind_ok]
  rw [hb]
  simp only [bind_ok]

/-- Main loop characterization: all elements qualify. -/
theorem loop_char (nums : Slice Std.I64)
    (hlen_le : nums.val.length ≤ 1000)
    (hrange : ∀ (i : Fin nums.val.length),
      1 ≤ (nums.val.get i).val ∧ (nums.val.get i).val ≤ 1000)
    (hall : ∀ (i : Fin nums.val.length),
      (nums.val.get i).val % 2 = 0 ∧ (nums.val.get i).val % 3 = 0) :
    ∀ (n : Nat) (s c : Std.I64) (i : Std.Usize),
      i.val + n = nums.val.length →
      0 ≤ s.val → 0 ≤ c.val →
      s.val + suffixSumVal nums i.val ≤ 2^63 - 1 →
      c.val = (i.val : Int) →
      ∃ S C : Std.I64,
        average_value_loop nums s c i = ok (S, C) ∧
        S.val = s.val + suffixSumVal nums i.val ∧ C.val = c.val + n := by
  intro n
  induction n with
  | zero =>
    intro s c i hi hs0 hc0 hbound hci
    have hilen : i.val = nums.val.length := by omega
    have hsuffix : suffixSumVal nums i.val = 0 := by
      unfold suffixSumVal
      rw [List.drop_eq_nil_iff.mpr (by omega)]
      simp
    refine ⟨s, c, ?_, by rw [hsuffix]; ring, by push_cast; ring⟩
    apply loop_step_done
    unfold average_value_loop.body
    simp only []
    have hi' : ¬ i < nums.len := by
      have : (i < nums.len) = (i.val < nums.val.length) := by
        rfl
      rw [this]; omega
    rw [if_neg hi']
  | succ n ih =>
    intro s c i hi hs0 hc0 hbound hci
    have hi : i.val < nums.val.length := by omega
    have hx := hall ⟨i.val, hi⟩
    have hxr := hrange ⟨i.val, hi⟩
    have hxpos : 0 ≤ (nums.val.get ⟨i.val, hi⟩).val := by omega
    set x := nums.val.get ⟨i.val, hi⟩ with hxdef
    have hsrec : suffixSumVal nums i.val = x.val + suffixSumVal nums (i.val + 1) :=
      suffixSumRec nums i.val hi
    have hpos_all : ∀ z, z ∈ nums.val → 0 ≤ z.val := by
      intro z hz
      obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hz
      have hjr := hrange ⟨j, hjlt⟩
      have hval : z.val = (nums.val.get ⟨j, hjlt⟩).val := by rw [← hj]; rfl
      omega
    have hx_le : x.val ≤ suffixSumVal nums i.val := by
      have hrest : 0 ≤ suffixSumVal nums (i.val + 1) := by
        unfold suffixSumVal
        apply List.sum_nonneg
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨z, hzmem, rfl⟩ := hy
        exact hpos_all z (List.mem_of_mem_drop hzmem)
      rw [hsrec]; omega
    have hsum_lt : s.val + x.val < 2^63 := by
      have h1 : s.val + x.val ≤ s.val + suffixSumVal nums i.val := by gcongr
      have h2 : s.val + suffixSumVal nums i.val ≤ 2^63 - 1 := hbound
      have h3 : (2:ℤ)^63 - 1 < 2^63 := by norm_num
      calc s.val + x.val ≤ s.val + suffixSumVal nums i.val := h1
        _ ≤ 2^63 - 1 := h2
        _ < 2^63 := h3
    have hcount_lt : c.val + 1 < 2^63 := by
      have hc1000 : c.val ≤ 1000 := by
        rw [hci]; have : i.val ≤ nums.val.length := le_of_lt hi; omega
      have h2 : (1001:ℤ) < 2^63 := by norm_num
      calc c.val + 1 ≤ 1001 := by omega
        _ < 2^63 := h2
    have hib : i.val + 1 < 2 ^ (UScalarTy.Usize).numBits := by
      have hnb : (UScalarTy.Usize).numBits = System.Platform.numBits := by simp
      rw [hnb]
      have h32 : (32:ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
      have hle : i.val + 1 ≤ 1001 := by omega
      calc i.val + 1 ≤ 1001 := hle
        _ < 2^32 := by norm_num
        _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
    set i1 : Std.Usize := (⟨i.val + 1, hib⟩ : Aeneas.Std.UScalar UScalarTy.Usize) with hi1def
    have hi1val : i1.val = i.val + 1 := rfl
    have hbody := body_eq nums s c i hib hi hxpos hx.1 hx.2 hs0 hc0 hsum_lt hcount_lt
    set S : Std.I64 := Aeneas.Std.IScalar.ofIntCore (s.val + x.val)
      (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
          rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
          constructor <;> rw [e] <;> omega) with hSdef
    set C : Std.I64 := Aeneas.Std.IScalar.ofIntCore (c.val + 1)
      (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
          rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
          constructor <;> rw [e] <;> omega) with hCdef
    have hSval : S.val = s.val + x.val := by rw [hSdef]; exact ofIntCore_val _ _
    have hCval : C.val = c.val + 1 := by rw [hCdef]; exact ofIntCore_val _ _
    have hstep : average_value_loop nums s c i = average_value_loop nums S C i1 :=
      loop_step_cont nums s c i S C i1 hbody
    have hS0 : 0 ≤ S.val := by rw [hSval]; omega
    have hC0 : 0 ≤ C.val := by rw [hCval]; omega
    have hSbound : S.val + suffixSumVal nums i1.val ≤ 2^63 - 1 := by
      rw [hSval, hi1val]
      have : s.val + x.val + suffixSumVal nums (i.val + 1)
          = s.val + suffixSumVal nums i.val := by rw [hsrec]; ring
      omega
    have hci1 : C.val = (i1.val : Int) := by rw [hCval, hi1val, hci]; push_cast; ring
    obtain ⟨S', C', hloop, hS'val, hC'val⟩ := ih S C i1 (by omega) hS0 hC0 hSbound hci1
    refine ⟨S', C', ?_, ?_, ?_⟩
    · rw [hstep, hloop]
    · rw [hS'val, hSval, hi1val]
      have : s.val + x.val + suffixSumVal nums (i.val + 1)
          = s.val + suffixSumVal nums i.val := by rw [hsrec]; ring
      omega
    · rw [hC'val, hCval]; push_cast; ring

/-- I64 division: when the inputs are nonnegative and in range, `/` returns the
    floor of the integer division of the values. -/
theorem i64_div_ok (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) (hb0 : b.val ≠ 0)
    (h : ¬(decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) && decide (b.val = -1)) = true)
    (hbound : -2^63 ≤ a.val / b.val ∧ a.val / b.val < 2^63) :
    a / b = ok (Aeneas.Std.IScalar.ofIntCore (a.val / b.val)
      (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
          rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
          constructor <;> rw [e] <;> omega)) := by
  show Aeneas.Std.IScalar.div a b = _
  unfold Aeneas.Std.IScalar.div
  rw [if_pos (by simpa using hb0), if_pos h]
  apply congrArg
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv]
  have hav : a.bv.toInt = a.val := rfl
  have hbv : b.bv.toInt = b.val := rfl
  simp only [hav, hbv, Int.tdiv_eq_ediv_of_nonneg ha]
  have hnn : (0:ℤ) ≤ (a.val) / (b.val) := Int.ediv_nonneg ha hb
  have hnb : (IScalarTy.I64).numBits = 64 := rfl
  have hlt : a.val / b.val < 2 ^ 64 := by
    have := hbound.2
    calc a.val / b.val < 2 ^ 63 := this
      _ ≤ 2 ^ 64 := by norm_num
  have hmodnat : (a.val / b.val % 2 ^ 64).toNat = (a.val / b.val).toNat := by
    congr 1
    rw [Int.emod_eq_of_lt hnn hlt]
  have hlt2 : 2 * (a.val / b.val).toNat < 2 ^ 64 := by
    have htn : ((a.val / b.val).toNat : ℤ) = a.val / b.val := Int.toNat_of_nonneg hnn
    have h1 : ((a.val / b.val).toNat : ℤ) < 2 ^ 63 := by rw [htn]; exact hbound.2
    have h2 : (a.val / b.val).toNat < 2 ^ 63 := by exact_mod_cast h1
    calc 2 * (a.val / b.val).toNat < 2 * 2 ^ 63 := by omega
      _ = 2 ^ 64 := by ring
  set q : ℤ := a.val / b.val with hq
  set n : ℕ := IScalarTy.I64.numBits with hn
  have hn64 : n = 64 := rfl
  have hqlt : q < 2 ^ n := by rw [hn64]; exact hlt
  have hqm : q % 2 ^ n = q := Int.emod_eq_of_lt hnn hqlt
  have htn : ((q).toNat : ℤ) = q := Int.toNat_of_nonneg hnn
  have hqtoNat_lt : (q).toNat < 2 ^ 63 := by
    have h1 : ((q).toNat : ℤ) < 2 ^ 63 := by rw [htn]; exact hbound.2
    exact_mod_cast h1
  have hm_lt : (q % 2 ^ n).toNat < 2 ^ n := by
    rw [hqm]
    have : (q).toNat < 2 ^ n := lt_trans hqtoNat_lt (by rw [hn64]; norm_num)
    omega
  set S : BitVec n := ⟨(q % 2 ^ n).toNat, hm_lt⟩ with hSdef
  have hS_toNat : S.toNat = (q % 2 ^ n).toNat := rfl
  have hS_lt : 2 * S.toNat < 2 ^ n := by
    rw [hS_toNat, hqm]
    calc 2 * (q).toNat < 2 * 2 ^ 63 := by omega
      _ = 2 ^ 64 := by ring
      _ = 2 ^ n := by rw [hn64]
  show q.bmod (2 ^ n) = S.toInt
  rw [BitVec.toInt_eq_toNat_of_lt hS_lt, hS_toNat, hqm]
  rw [← htn]
  apply Int.bmod_eq_of_le
  · have : (0:ℤ) ≤ q := hnn
    have hpos : (0:ℤ) ≤ ((2:ℤ)^n)/2 := by positivity
    push_cast
    omega
  · have hq63 : q < 2 ^ 63 := hbound.2
    push_cast
    rw [show ((2:ℤ)^n) = (2:ℤ)^64 by rw [hn64]]
    norm_num
    omega

end Aegis.AverageValue.Helpers

end -- Aegis.AverageValue.Helpers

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
    ∃ r : Std.I64, Aegis.AverageValue.average_value nums = ok r := by
  sorry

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
  -- all elements qualify
  have hall' : ∀ (i : Fin nums.val.length),
      (nums.val.get i).val % 2 = 0 ∧ (nums.val.get i).val % 3 = 0 := by
    intro i; exact (hall i)
  -- every element val is in [1,1000]
  have hval_le : ∀ z ∈ nums.val, z.val ≤ 1000 := by
    intro z hz
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hz
    have := hrange ⟨j, hjlt⟩
    have hval : z.val = (nums.val.get ⟨j, hjlt⟩).val := by rw [← hj]; rfl
    rw [hval]; exact this.2
  -- totalSum bound
  have htotal_le : totalSum nums ≤ 1000 * 1000 := by
    unfold totalSum
    have hle : ∀ z ∈ (nums.val.map (fun x => x.val)), z ≤ 1000 := by
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hval_le w hw
    have hsum_le : (nums.val.map (fun x => x.val)).sum ≤ (nums.val.map (fun x => x.val)).length * 1000 := by
      apply List.sum_le_length_nsmul
      intro z hz; exact hle z hz
    rw [List.length_map] at hsum_le
    have hlen : nums.val.length ≤ 1000 := hlen_le
    have hmul : (nums.val.length : Int) * 1000 ≤ 1000 * 1000 := by
      have hcast : (nums.val.length : Int) ≤ 1000 := by exact_mod_cast hlen
      nlinarith [hcast]
    exact le_trans hsum_le hmul
  -- apply loop characterization
  obtain ⟨S, C, hloop, hSval, hCval⟩ :=
    Aegis.AverageValue.Helpers.loop_char nums hlen_le hrange hall'
      nums.val.length 0#i64 0#i64 0#usize (by simp) (by decide) (by decide)
      (by
        -- 0 + suffixSumVal nums 0 ≤ 2^63 - 1
        have h0 : Aegis.AverageValue.Helpers.suffixSumVal nums (0#usize).val = totalSum nums := by
          show Aegis.AverageValue.Helpers.suffixSumVal nums 0 = totalSum nums
          unfold Aegis.AverageValue.Helpers.suffixSumVal totalSum
          simp
        rw [show (0#i64).val = 0 from by decide, h0]
        have hbig : (1000000 : ℤ) ≤ 2^63 - 1 := by norm_num
        have := htotal_le
        omega) (by decide)
  -- C.val = length
  have hCval_len : C.val = (nums.val.length : Int) := by
    rw [hCval]; simp
  have hCpos : 0 < C.val := by rw [hCval_len]; exact_mod_cast hlen_pos
  have hCne : C.val ≠ 0 := by omega
  -- S.val = totalSum
  have hSval_total : S.val = totalSum nums := by
    rw [hSval]
    have h0 : Aegis.AverageValue.Helpers.suffixSumVal nums (0#usize).val = totalSum nums := by
      show Aegis.AverageValue.Helpers.suffixSumVal nums 0 = totalSum nums
      unfold Aegis.AverageValue.Helpers.suffixSumVal totalSum
      simp
    rw [show (0#i64).val = 0 from by decide, h0]; ring
  -- average_value reduces
  have havg : Aegis.AverageValue.average_value nums = S / C := by
    unfold Aegis.AverageValue.average_value
    rw [hloop]
    simp only [bind_ok]
    show (if C = (0#i64) then ok (0#i64) else S / C) = S / C
    rw [if_neg (show ¬ (C = (0#i64)) by
      intro h; apply hCne; have hcv : C.val = (0#i64).val := by rw [h]
      simp only [show (0#i64).val = 0 from by decide] at hcv; exact hcv)]
  -- bounds for division
  have hval_ge : ∀ z ∈ nums.val, (0:ℤ) ≤ z.val := by
    intro z hz
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hz
    have := hrange ⟨j, hjlt⟩
    have hval : z.val = (nums.val.get ⟨j, hjlt⟩).val := by rw [← hj]; rfl
    rw [hval]; omega
  have hSnn : 0 ≤ S.val := by
    rw [hSval_total]; unfold totalSum
    apply List.sum_nonneg
    intro z hz; simp only [List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
    exact hval_ge w hw
  have hCnn : 0 ≤ C.val := by omega
  have hbound_div : -2^63 ≤ S.val / C.val ∧ S.val / C.val < 2^63 := by
    constructor
    · have : (0:ℤ) ≤ S.val / C.val := Int.ediv_nonneg hSnn hCnn
      have : (-2:ℤ)^63 ≤ 0 := by norm_num
      omega
    · have hle : S.val / C.val ≤ S.val := Int.ediv_le_self C.val hSnn
      have hSlt : S.val < 2^63 := by
        rw [hSval_total]; exact lt_of_le_of_lt htotal_le (by norm_num)
      omega
  -- overflow condition
  have hover : ¬(decide (S.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide (C.val = -1)) = true := by
    have hmin : Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64 = -(2^63) := by
      rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]; norm_num
    have hfalse : decide (S.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) = false := by
      rw [decide_eq_false_iff_not]
      intro hc
      rw [hmin] at hc
      omega
    rw [hfalse]
    simp
  set r : Std.I64 := Aeneas.Std.IScalar.ofIntCore (S.val / C.val)
    (by have hb64 : (Aeneas.Std.IScalarTy.I64).numBits = 64 := rfl
        rw [hb64]; have e : (2:ℤ)^(64-1) = 2^63 := by norm_num
        constructor <;> rw [e] <;> omega) with hr_def
  have hr : S / C = ok r := Aegis.AverageValue.Helpers.i64_div_ok S C hSnn hCnn hCne hover hbound_div
  refine ⟨r, ?_, ?_⟩
  · rw [havg]; exact hr
  · -- r.val = totalSum / length
    have hrv : r.val = S.val / C.val := by
      rw [hr_def]; exact Aegis.AverageValue.Helpers.ofIntCore_val _ _
    rw [hrv, hSval_total, hCval_len]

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
