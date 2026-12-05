import Aegis.PrefixesDivBy5.Code.Funs

/-
Proof of `spec_2` (binary-prefix-divisible-by-5).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.PrefixesDivBy5.TotalHelpers

/-!
Total correctness helpers for `prefixes_div_by5`.
-/

open Aeneas Std

namespace Aegis.PrefixesDivBy5.TotalHelpers

open Aegis.PrefixesDivBy5

/-- Unfolding equation for the Aeneas `loop`. -/
theorem loop_unfold {α β : Type} (body : α → Aeneas.Std.Result (Aeneas.Std.ControlFlow α β))
    (x : α) :
    Aeneas.Std.loop body x =
      body x >>= (fun r =>
        (match r with
          | Aeneas.Std.ControlFlow.cont y => Aeneas.Std.loop body y
          | Aeneas.Std.ControlFlow.done y => Aeneas.Std.Result.ok y :
            Aeneas.Std.Result β)) := by
  rw [Aeneas.Std.loop.eq_1]
  rfl

/-- `index_usize` succeeds when the index is in bounds. -/
theorem index_usize_ok {α : Type} (v : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize)
    (h : ↑i < v.length) :
    v.index_usize i = Aeneas.Std.Result.ok ((↑v)[↑i]) := by
  unfold Aeneas.Std.Slice.index_usize
  show (match ((↑v : List α)[(↑i : Nat)]?) with | none => _ | some x => Aeneas.Std.Result.ok x)
      = Aeneas.Std.Result.ok ((↑v : List α)[(↑i : Nat)])
  have hlist : ((↑v : List α)[(↑i : Nat)]?) = some ((↑v : List α)[(↑i : Nat)]) :=
    getElem?_pos (↑v : List α) (↑i : Nat) h
  rw [hlist]

/-- `Vec.push` succeeds when the length bound holds. -/
theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length < Aeneas.Std.Usize.max) :
    ∃ v1 : alloc.vec.Vec α, v.push x = Aeneas.Std.Result.ok v1 ∧ v1.val = v.val.concat x := by
  unfold alloc.vec.Vec.push
  have hsecond : decide ((v.val.length + 1) ≤ Aeneas.Std.Usize.max) = true := by
    simp only [decide_eq_true_iff]; omega
  have hcond : (decide ((v.val.length + 1) ≤ Aeneas.Std.U32.max) ||
      decide ((v.val.length + 1) ≤ Aeneas.Std.Usize.max)) = true := by
    rw [hsecond]; simp
  rw [dif_pos hcond]
  refine ⟨_, rfl, ?_⟩
  exact alloc.vec.Vec.from_val (v.val.concat x) (alloc.vec.Vec.push._proof_2 v x hcond)

/-- `UScalar.add` of in-bounded values returns `ok`. -/
theorem UScalar_add_ok (x y : Aeneas.Std.Usize)
    (h : Aeneas.Std.UScalar.inBounds Aeneas.Std.UScalarTy.Usize (x.val + y.val)) :
    ∃ z, x.add y = Aeneas.Std.Result.ok z ∧ z.val = x.val + y.val := by
  have hb := h
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hcb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (x.val + y.val) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    simp only [decide_eq_true_iff]; exact hb
  rw [dif_pos hcb]
  refine ⟨Aeneas.Std.UScalar.ofNatCore (x.val + y.val) hb, rfl, ?_⟩
  exact Aeneas.Std.UScalar.ofNatCore_val_eq hb

/-- A `Usize` addition by a value that stays in bounds succeeds. -/
theorem uadd_ok (i : Aeneas.Std.Usize) (k : Aeneas.Std.Usize)
    (h : i.val + k.val ≤ Aeneas.Std.Usize.max) :
    ∃ j : Aeneas.Std.Usize, i + k = Aeneas.Std.Result.ok j ∧ j.val = i.val + k.val := by
  have hb : Aeneas.Std.UScalar.inBounds Aeneas.Std.UScalarTy.Usize (i.val + k.val) := by
    unfold Aeneas.Std.UScalar.inBounds
    have hpow := Aeneas.Std.Usize.max_succ_eq_pow
    have hbit := Aeneas.Std.UScalarTy.Usize_numBits_eq
    rw [hbit]; omega
  obtain ⟨j, hj_eq, hj_val⟩ := UScalar_add_ok _ _ hb
  exact ⟨j, hj_eq, hj_val⟩

/-! ### Bit-level arithmetic helpers -/

theorem bitvec_msb_false_of_lt (x : BitVec 64) (hx : x.toNat < 2^63) :
    x.msb = false := by
  unfold BitVec.msb BitVec.getMsbD BitVec.getLsbD
  norm_num
  exact Nat.testBit_lt_two_pow hx

theorem bitvec_umod_val (x y : BitVec 64) :
    (x.umod y).toNat = x.toNat % y.toNat := by
  unfold BitVec.umod
  simp

theorem bitvec_srem_val_nonneg (x y : BitVec 64)
    (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x.srem y).toNat = x.toNat % y.toNat := by
  unfold BitVec.srem
  rw [bitvec_msb_false_of_lt x hx, bitvec_msb_false_of_lt y hy]
  exact bitvec_umod_val x y

theorem i64_toNat_val (x : Aeneas.Std.I64) (hx : 0 ≤ x.val) : x.bv.toNat = x.val.toNat := by
  have hv : x.val = x.bv.toInt := rfl
  unfold BitVec.toInt at hv
  by_cases h : 2 * x.bv.toNat < 2^64
  · rw [if_pos h] at hv; omega
  · rw [if_neg h] at hv
    have := BitVec.isLt x.bv
    omega

theorem i64_mod_value (x d : Aeneas.Std.I64) (hd : d.val ≠ 0)
    (hx : 0 ≤ x.val) (hdpos : 0 ≤ d.val) :
    ∃ v : Aeneas.Std.I64, x % d = Aeneas.Std.Result.ok v ∧ v.val = x.val % d.val := by
  refine ⟨x.bv.srem d.bv#iscalar, ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem x d = _
    unfold Aeneas.Std.IScalar.rem
    rw [if_pos]
    simp [hd]
  · have hwit : (x.bv.srem d.bv#iscalar : Aeneas.Std.I64).bv = x.bv.srem d.bv := rfl
    have hxn : x.bv.toNat < 2^63 := by
      have hv : x.val = x.bv.toInt := rfl
      unfold BitVec.toInt at hv
      have := BitVec.isLt x.bv
      by_cases h : 2 * x.bv.toNat < 2^64
      · rw [if_pos h] at hv; omega
      · rw [if_neg h] at hv; omega
    have hdn : d.bv.toNat < 2^63 := by
      have hv : d.val = d.bv.toInt := rfl
      unfold BitVec.toInt at hv
      have := BitVec.isLt d.bv
      by_cases h : 2 * d.bv.toNat < 2^64
      · rw [if_pos h] at hv; omega
      · rw [if_neg h] at hv; omega
    have hval_x : x.bv.toNat = x.val.toNat := i64_toNat_val x hx
    have hval_d : d.bv.toNat = d.val.toNat := i64_toNat_val d hdpos
    have hres : (x.bv.srem d.bv).toNat = x.bv.toNat % d.bv.toNat :=
      bitvec_srem_val_nonneg x.bv d.bv hxn hdn
    have hdpos_nat : 0 < d.bv.toNat := by
      rw [hval_d]; omega
    have hreslt : (x.bv.srem d.bv).toNat < 2^63 := by
      have := Nat.mod_lt (x.bv.toNat) hdpos_nat
      rw [hres]; omega
    have hlt2 : 2 * (x.bv.srem d.bv).toNat < 2^64 := by omega
    change (x.bv.srem d.bv#iscalar : Aeneas.Std.I64).bv.toInt = x.val % d.val
    rw [hwit]
    have htoNat : (x.bv.srem d.bv).toInt = (x.bv.srem d.bv).toNat := by
      have hnumbits : (Aeneas.Std.IScalarTy.I64).numBits = 64 :=
        Aeneas.Std.IScalarTy.I64_numBits_eq
      show (if 2 * (x.bv.srem d.bv).toNat < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits)
        then ((x.bv.srem d.bv).toNat : ℤ) else _) = _
      rw [hnumbits, if_pos (by omega)]
    show (x.bv.srem d.bv).toInt = x.val % d.val
    rw [htoNat, hres, hval_x, hval_d]
    have hxv : (x.val.toNat : ℤ) = x.val := Int.toNat_of_nonneg hx
    have hdv : (d.val.toNat : ℤ) = d.val := Int.toNat_of_nonneg hdpos
    have hnat : (((x.val.toNat % d.val.toNat : ℕ)) : ℤ)
        = (x.val.toNat : ℤ) % (d.val.toNat : ℤ) := Int.natCast_emod _ _
    rw [hnat, hxv, hdv]

/-! ### `tryMk`-based arithmetic helpers for I64 -/

/-- A multiplication of in-bounded I64 values returns `ok`. -/
theorem i64_mul_ok (a b : Aeneas.Std.I64)
    (h : -(2:ℤ)^63 ≤ a.val * b.val ∧ a.val * b.val < (2:ℤ)^63) :
    ∃ c : Aeneas.Std.I64, a * b = Aeneas.Std.Result.ok c ∧ c.val = a.val * b.val := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val * b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hnumbits : (Aeneas.Std.IScalarTy.I64).numBits = 64 :=
      Aeneas.Std.IScalarTy.I64_numBits_eq
    rw [hnumbits]
    simp only [decide_eq_true_iff]
    constructor
    · convert h.1 using 2 <;> norm_num
    · convert h.2 using 2 <;> norm_num
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val * b.val) ?_, ?_, ?_⟩
  · exact h
  · show Aeneas.Std.IScalar.mul a b = _
    unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · exact Aeneas.Std.IScalar.ofInt_val_eq h

/-- An addition of in-bounded I64 values returns `ok`. -/
theorem i64_add_ok (a b : Aeneas.Std.I64)
    (h : -(2:ℤ)^63 ≤ a.val + b.val ∧ a.val + b.val < (2:ℤ)^63) :
    ∃ c : Aeneas.Std.I64, a + b = Aeneas.Std.Result.ok c ∧ c.val = a.val + b.val := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    have hnumbits : (Aeneas.Std.IScalarTy.I64).numBits = 64 :=
      Aeneas.Std.IScalarTy.I64_numBits_eq
    rw [hnumbits]
    simp only [decide_eq_true_iff]
    constructor
    · convert h.1 using 2 <;> norm_num
    · convert h.2 using 2 <;> norm_num
  refine ⟨Aeneas.Std.IScalar.ofIntCore (a.val + b.val) ?_, ?_, ?_⟩
  · exact h
  · show Aeneas.Std.IScalar.add a b = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcb]
    rfl
  · exact Aeneas.Std.IScalar.ofInt_val_eq h

/-- Main termination lemma: the loop returns `ok` for any starting state with a
bounded number of remaining iterations. -/
theorem loop_total (nums : Aeneas.Std.Slice Std.I64)
    (hlenmax : nums.val.length ≤ Aeneas.Std.Usize.max)
    (h_bin : ∀ j, j < nums.val.length →
      ((nums.val[j]?).map (fun x => x.val)).getD 0 = 0 ∨
      ((nums.val[j]?).map (fun x => x.val)).getD 0 = 1) :
    ∀ (n : Nat) (answer : alloc.vec.Vec Bool) (rem : Std.I64) (i : Std.Usize),
      answer.val.length ≤ i.val → i.val ≤ nums.val.length →
      0 ≤ rem.val ∧ rem.val ≤ 4 →
      nums.val.length - i.val ≤ n →
      ∃ r : alloc.vec.Vec Bool, prefixes_div_by5_loop nums answer rem i = Aeneas.Std.Result.ok r := by
  intro n
  induction n with
  | zero =>
    intro answer rem i hlen hle hrem _
    obtain ⟨hrem_nonneg, hrem_le⟩ := hrem
    -- i.val = nums.val.length
    refine ⟨answer, ?_⟩
    have hval : i.val = nums.val.length := by omega
    unfold prefixes_div_by5_loop
    rw [loop_unfold]
    show prefixes_div_by5_loop.body nums answer rem i >>= _ = _
    unfold prefixes_div_by5_loop.body
    rw [if_neg]
    · simp
    · show ¬ (i < nums.len)
      intro hlt
      have h1 : i.val < (nums.len).val := hlt
      have h2 : (nums.len).val = nums.val.length := rfl
      rw [h2] at h1
      omega
  | succ n ih =>
    intro answer rem i hlen hle hrem hmeasure
    obtain ⟨hrem_nonneg, hrem_le⟩ := hrem
    by_cases hcase : i.val = nums.val.length
    · -- same as zero case: return ok answer
      refine ⟨answer, ?_⟩
      unfold prefixes_div_by5_loop
      rw [loop_unfold]
      show prefixes_div_by5_loop.body nums answer rem i >>= _ = _
      unfold prefixes_div_by5_loop.body
      rw [if_neg]
      · simp
      · show ¬ (i < nums.len)
        intro hlt
        have h1 : i.val < (nums.len).val := hlt
        have h2 : (nums.len).val = nums.val.length := rfl
        rw [h2] at h1
        omega
    · -- i.val < nums.val.length: take the if branch
      have hlt : i.val < nums.val.length := by omega
      -- bounds for i and answer
      have hanl_lt : answer.val.length < Aeneas.Std.Usize.max := by omega
      have hi_lt_len : (i : Nat) < nums.val.length := hlt
      -- generalize the index value
      set idx : Aeneas.Std.I64 := ((↑nums)[↑i]) with hidx_def
      -- 1. index_usize ok
      have hidx : nums.index_usize i = Aeneas.Std.Result.ok idx :=
        index_usize_ok nums i hi_lt_len
      -- 2. rem * 2 ok
      have h2val : ((2#i64) : Aeneas.Std.I64).val = 2 := by decide
      have hmul : ∃ c, rem * 2#i64 = Aeneas.Std.Result.ok c ∧ c.val = rem.val * 2 := by
        apply i64_mul_ok rem (2#i64)
        rw [h2val]
        constructor <;> nlinarith [hrem_nonneg, hrem_le]
      obtain ⟨c2, hc2_eq, hc2_val⟩ := hmul
      -- 3. i2 + i3 ok (i3 = nums[i] which is 0 or 1, nonneg)
      have hi3_get : ((nums.val[(↑i : Nat)]?).map (fun x => x.val)).getD 0 = idx.val := by
        have : (nums.val[(↑i : Nat)]?) = some idx := by
          rw [hidx_def]; exact getElem?_pos _ (↑i : Nat) hi_lt_len
        rw [this]; simp
      have hi3_bounds : 0 ≤ idx.val ∧ idx.val ≤ 1 := by
        rcases h_bin ↑i hi_lt_len with h | h <;> rw [hi3_get] at h <;> rw [h] <;> norm_num
      have hadd : ∃ c, (c2 + idx) = Aeneas.Std.Result.ok c ∧
          c.val = c2.val + idx.val := by
        apply i64_add_ok c2 idx
        have hc2nonneg : 0 ≤ c2.val := by rw [hc2_val]; omega
        have hub : c2.val ≤ 8 := by rw [hc2_val]; omega
        refine ⟨?_, ?_⟩ <;>
          (have := hi3_bounds.1; have := hi3_bounds.2; omega)
      obtain ⟨c3, hc3_eq, hc3_val⟩ := hadd
      -- 4. i4 % 5 ok
      have h5val : ((5#i64) : Aeneas.Std.I64).val = 5 := by decide
      have hmod : ∃ v, c3 % 5#i64 = Aeneas.Std.Result.ok v ∧
          v.val = c3.val % ((5#i64 : Aeneas.Std.I64).val) := by
        apply i64_mod_value c3 (5#i64)
        · rw [h5val]; norm_num
        · -- 0 ≤ c3.val
          have hc2_nonneg : 0 ≤ c2.val := by rw [hc2_val]; omega
          rw [hc3_val]; omega
        · rw [h5val]; norm_num
      obtain ⟨v4, hv4_eq, hv4_val⟩ := hmod
      -- 5. push ok
      obtain ⟨ans1, hpush_eq, hpush_val⟩ := push_ok answer (v4 = 0#i64) hanl_lt
      -- 6. i + 1 ok
      have h1val : ((1#usize) : Aeneas.Std.Usize).val = 1 := by decide
      obtain ⟨j5, hi5_eq, hi5_val⟩ := uadd_ok i (1#usize) (by omega)
      -- the body reduces to ok (cont (ans1, v4, j5))
      have hbody : prefixes_div_by5_loop.body nums answer rem i =
          Aeneas.Std.Result.ok (Aeneas.Std.ControlFlow.cont (ans1, v4, j5)) := by
        unfold prefixes_div_by5_loop.body
        rw [if_pos (by show (i < nums.len); exact hlt)]
        simp [hc2_eq, hidx, hc3_eq, hv4_eq, hpush_eq, hi5_eq]
      -- now reduce the loop one step, then apply the induction hypothesis
      have hstep : prefixes_div_by5_loop nums answer rem i =
          prefixes_div_by5_loop nums ans1 v4 j5 := by
        unfold prefixes_div_by5_loop
        rw [loop_unfold]
        show prefixes_div_by5_loop.body nums answer rem i >>= _ = _
        rw [hbody]
        simp
      rw [hstep]
      have hlen_ans1 : ans1.val.length = answer.val.length + 1 := by
        rw [hpush_val]; simp
      have hj5_val : j5.val = i.val + 1 := by rw [hi5_val]; simp
      have hc3_nonneg : (0 : ℤ) ≤ c3.val := by
        have hc2_nonneg : 0 ≤ c2.val := by rw [hc2_val]; omega
        rw [hc3_val]; omega
      refine ih ans1 v4 j5 ?_ ?_ ?_ ?_
      · rw [hlen_ans1, hj5_val]; omega
      · rw [hj5_val]; omega
      · refine ⟨?_, ?_⟩
        · rw [hv4_val]
          have h5 : ((5#i64) : Aeneas.Std.I64).val = 5 := by decide
          rw [h5]; exact Int.emod_nonneg _ (by norm_num)
        · rw [hv4_val]
          have h5 : ((5#i64) : Aeneas.Std.I64).val = 5 := by decide
          rw [h5]; omega
      · rw [hj5_val]; omega

end Aegis.PrefixesDivBy5.TotalHelpers

end -- Aegis.PrefixesDivBy5.TotalHelpers

/-!
# Specifications of `Aegis.PrefixesDivBy5.prefixes_div_by5`

LeetCode problem `binary-prefix-divisible-by-5`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.PrefixesDivBy5

def ival (nums : Slice Std.I64) (j : Nat) : Int :=
  ((nums.val[j]?).map (fun x => x.val)).getD 0

def prefixVal (nums : Slice Std.I64) (i : Nat) : Int :=
  ((List.range (i + 1)).map (fun j => ival nums j * (2 : Int) ^ (i - j))).sum

def rem (nums : Slice Std.I64) (i : Nat) : Int :=
  prefixVal nums i % 5

/-- For every i with 0 <= i < len(nums), define X_i = sum_{j=0}^{i} nums[j] * 2^(i-j). Whenever prefixes_div_by5 nums returns a result r, it holds that len(r) = len(nums) and, for every i with 0 <= i < len(nums), r[i] = true if and only if there exists an integer q with X_i = 5*q.
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_1 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) :
    r.val.length = nums.val.length ∧
      (∀ i, i < nums.val.length →
        (r.val[i]? = some true ↔ ∃ q : Int, prefixVal nums i = 5 * q)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r), r.val.length = nums.val.length ∧
      (∀ i, i < nums.val.length →
        (r.val[i]? = some true ↔ ∃ q : Int, prefixVal nums i = 5 * q))) := by
  sorry

/-- For every nums satisfying the preconditions, the call prefixes_div_by5 nums returns a result r; it does not fail, panic, overflow, or access an out-of-bounds index.
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_2 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1) :
    ∃ r : alloc.vec.Vec Bool, Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r := by
  have hlenmax : nums.val.length ≤ Aeneas.Std.Usize.max := by
    have h := Aeneas.Std.Usize.max_succ_eq_pow
    rcases System.Platform.numBits_eq with h32 | h64
    · rw [h32] at h; omega
    · rw [h64] at h; omega
  have h_bin' : ∀ j, j < nums.val.length →
      ((nums.val[j]?).map (fun x => x.val)).getD 0 = 0 ∨
      ((nums.val[j]?).map (fun x => x.val)).getD 0 = 1 := h_bin
  obtain ⟨r, hr⟩ :=
    Aegis.PrefixesDivBy5.TotalHelpers.loop_total nums hlenmax h_bin'
      nums.val.length (alloc.vec.Vec.new Bool) 0#i64 0#usize
      (by simp) (by simp) ⟨by decide, by decide⟩ (by simp)
  exact ⟨r, hr⟩

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1), ∃ r : alloc.vec.Vec Bool, Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) := by
  sorry

/-- Whenever prefixes_div_by5 nums returns a result r, for every i and k with 0 <= i, 1 <= k, and i+k < len(nums), if nums[j] = 0 for every j with i < j <= i+k, then r[i+k] = r[i].
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_3 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) :
    ∀ i k : Nat, 1 ≤ k → i + k < nums.val.length →
      (∀ j, i < j → j ≤ i + k → ival nums j = 0) → r.val[i + k]? = r.val[i]? := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r), ∀ i k : Nat, 1 ≤ k → i + k < nums.val.length →
      (∀ j, i < j → j ≤ i + k → ival nums j = 0) → r.val[i + k]? = r.val[i]?) := by
  sorry

/-- Whenever prefixes_div_by5 nums returns a result r, if nums[j] = 1 for every j with 0 <= j < len(nums), then for every i with 0 <= i < len(nums), r[i] = true if and only if (i+1) mod 4 = 0.
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_4 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) :
    (∀ j, j < nums.val.length → ival nums j = 1) →
      ∀ i, i < nums.val.length → (r.val[i]? = some true ↔ (i + 1) % 4 = 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r), (∀ j, j < nums.val.length → ival nums j = 1) →
      ∀ i, i < nums.val.length → (r.val[i]? = some true ↔ (i + 1) % 4 = 0)) := by
  sorry

/-- Whenever prefixes_div_by5 nums returns a result r, for every i with 0 <= i and i+1 < len(nums), if r[i] = true, then r[i+1] = true if and only if nums[i+1] = 0.
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_5 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) :
    ∀ i, i + 1 < nums.val.length → r.val[i]? = some true →
      (r.val[i + 1]? = some true ↔ ival nums (i + 1) = 0) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r), ∀ i, i + 1 < nums.val.length → r.val[i]? = some true →
      (r.val[i + 1]? = some true ↔ ival nums (i + 1) = 0)) := by
  sorry

/-- For every i with 0 <= i < len(nums), define X_i = sum_{j=0}^{i} nums[j] * 2^(i-j), and let rem_i be the unique integer with 0 <= rem_i < 5 and X_i congruent to rem_i modulo 5. Whenever prefixes_div_by5 nums returns a result r, it holds that rem_0 = nums[0], that rem_{i+1} = (2*rem_i + nums[i+1]) mod 5 for every i with 0 <= i and i+1 < len(nums), and that r[i] = true if and only if rem_i = 0 for every i with 0 <= i < len(nums).
  Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000 and, for every j with 0 <= j < len(nums), nums[j] = 0 or nums[j] = 1. -/
theorem spec_6 (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r) :
    rem nums 0 = ival nums 0 ∧
      (∀ i, i + 1 < nums.val.length →
        rem nums (i + 1) = (2 * rem nums i + ival nums (i + 1)) % 5) ∧
        (∀ i, i < nums.val.length → (r.val[i]? = some true ↔ rem nums i = 0)) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (h_len_ge : 1 ≤ nums.val.length) (h_len_le : nums.val.length ≤ 100000)
    (h_bin : ∀ j, j < nums.val.length → ival nums j = 0 ∨ ival nums j = 1)
    (r : alloc.vec.Vec Bool) (hr : Aegis.PrefixesDivBy5.prefixes_div_by5 nums = ok r), rem nums 0 = ival nums 0 ∧
      (∀ i, i + 1 < nums.val.length →
        rem nums (i + 1) = (2 * rem nums i + ival nums (i + 1)) % 5) ∧
        (∀ i, i < nums.val.length → (r.val[i]? = some true ↔ rem nums i = 0))) := by
  sorry

end AegisSpec.PrefixesDivBy5
