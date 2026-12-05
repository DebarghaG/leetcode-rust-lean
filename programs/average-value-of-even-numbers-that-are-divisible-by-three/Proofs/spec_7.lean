import Aegis.AverageValue.Code.Funs
import Aeneas

/-
Proof of `spec_7` (average-value-of-even-numbers-that-are-divisible-by-three).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AverageValue.Code.Helpers

/-!
Helper lemmas for computing `average_value_loop` and bridging I64 modular
arithmetic to the integer `%` used in `Qualifies`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.AverageValue

namespace Aegis.AverageValue.SpecHelpers

/-- The value of `ofIntCore x` is `x` when `x` is in the signed 64-bit range. -/
theorem ofIntCore_val (x : ℤ) (h0 : -(2^63) ≤ x) (h1 : x ≤ 2^63 - 1) :
    (Aeneas.Std.IScalar.ofIntCore x (by
      have hnb : IScalarTy.I64.numBits = 64 := rfl
      rw [hnb]; constructor <;> omega)).val = x := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  show ((⟨(x % 2^64).toNat, _⟩ : BitVec 64)).toInt = x
  have hlt : (x % 2^64).toNat < 2^64 := by
    have h1 := Int.emod_nonneg x (show (2:ℤ)^64 ≠ 0 by norm_num)
    have h2 := Int.emod_lt_of_pos x (show (0:ℤ) < 2^64 by norm_num)
    omega
  have heq : (⟨(x % 2^64).toNat, hlt⟩ : BitVec 64) = BitVec.ofInt 64 x := rfl
  rw [heq]
  exact BitVec.toInt_ofInt_eq_self (by norm_num) (by rw [show (64:Nat)-1 = 63 from rfl]; omega)
    (by rw [show (64:Nat)-1 = 63 from rfl]; omega)

/-- Two `I64` values with equal value field are equal. -/
theorem i64_eq_of_val (a b : Std.I64) (h : a.val = b.val) : a = b := by
  apply IScalar.val_eq_imp; exact h

/-- Build an `I64` from a natural number that fits in 63 bits. -/
def natToI64 (n : Nat) (h : n < 2^63) : Std.I64 :=
  IScalar.ofIntCore (n : ℤ) (by
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]; constructor <;> simp <;> omega)

/-- The value of `natToI64 n` is `n`. -/
theorem natToI64_val (n : Nat) (h : n < 2^63) :
    (natToI64 n h).val = n := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  show ((⟨((n : ℤ) % 2^64).toNat, _⟩ : BitVec 64)).toInt = (n : ℤ)
  have hlt : ((n : ℤ) % 2^64).toNat < 2^64 := by
    have h1 := Int.emod_nonneg (n : ℤ) (show (2:ℤ)^64 ≠ 0 by norm_num)
    have h2 := Int.emod_lt_of_pos (n : ℤ) (show (0:ℤ) < 2^64 by norm_num)
    omega
  have heq : (⟨((n : ℤ) % 2^64).toNat, hlt⟩ : BitVec 64) = BitVec.ofInt 64 (n : ℤ) := rfl
  rw [heq]
  exact BitVec.toInt_ofInt_eq_self (by norm_num) (by rw [show (64:Nat)-1 = 63 from rfl]; omega)
    (by rw [show (64:Nat)-1 = 63 from rfl]; omega)

/-- Build an `I64` from an integer that fits in the signed 64-bit range. -/
def intToI64 (n : ℤ) (h0 : -(2^63) ≤ n) (h1 : n ≤ 2^63 - 1) : Std.I64 :=
  IScalar.ofIntCore n (by
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]; constructor <;> omega)

/-- The value of `intToI64 n` is `n`. -/
theorem intToI64_val (n : ℤ) (h0 : -(2^63) ≤ n) (h1 : n ≤ 2^63 - 1) :
    (intToI64 n h0 h1).val = n := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  show ((⟨(n % 2^64).toNat, _⟩ : BitVec 64)).toInt = n
  have hlt : (n % 2^64).toNat < 2^64 := by
    have h1 := Int.emod_nonneg n (show (2:ℤ)^64 ≠ 0 by norm_num)
    have h2 := Int.emod_lt_of_pos n (show (0:ℤ) < 2^64 by norm_num)
    omega
  have heq : (⟨(n % 2^64).toNat, hlt⟩ : BitVec 64) = BitVec.ofInt 64 n := rfl
  rw [heq]
  exact BitVec.toInt_ofInt_eq_self (by norm_num) (by rw [show (64:Nat)-1 = 63 from rfl]; omega)
    (by rw [show (64:Nat)-1 = 63 from rfl]; omega)

/-- The value of a monadic I64 addition is the sum of the values, when both
operands are in the signed 64-bit range. -/
theorem add_val (a b : Std.I64) (ha0 : 0 ≤ a.val) (hb0 : 0 ≤ b.val)
    (hsum0 : 0 ≤ a.val + b.val) (hsum1 : a.val + b.val ≤ 2^63 - 1) :
    ∃ v : Std.I64, ((a + b : Result Std.I64)) = ok v ∧ v.val = a.val + b.val := by
  have he : (a + b : Result Std.I64) = IScalar.add a b := rfl
  rw [he]
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have hcb : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]; simp only [decide_eq_true_eq]; omega
  rw [dif_pos hcb]
  refine ⟨_, rfl, ?_⟩
  exact ofIntCore_val (a.val + b.val) (by omega) (by omega)

/-- The value of a monadic Usize `+1` is `i + 1`, when the result fits. -/
theorem uadd_one (i : Std.Usize)
    (hi : i.val + 1 < 2^(Std.UScalarTy.Usize.numBits)) :
    ∃ v : Std.Usize, (i + 1#usize : Result Std.Usize) = ok v ∧ v.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, hi⟩, ?_, rfl⟩
  have h1lt : (1 : Nat) < 2 ^ (Std.UScalarTy.Usize.numBits) := by
    have h32 : 32 ≤ Std.UScalarTy.Usize.numBits := by
      show 32 ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    have h1 : (1:Nat) ≤ Std.UScalarTy.Usize.numBits := le_trans (by norm_num) h32
    calc (1:Nat) < 2^1 := by norm_num
      _ ≤ 2^(Std.UScalarTy.Usize.numBits) := Nat.pow_le_pow_right (by norm_num) h1
  show UScalar.add i (⟨1, h1lt⟩ : Std.Usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
  rw [show (⟨1, h1lt⟩ : Std.Usize).val = 1 from rfl]
  unfold Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by unfold Aeneas.Std.UScalar.check_bounds; simp only [decide_eq_true_eq]; exact hi)]
  rfl

/-- A Usize value bounded by a small natural fits plus one into the address
space, since the platform word size is at least `32`. -/
theorem usize_add_one_lt_two_pow (i : Std.Usize) (hi : i.val < 1000) :
    i.val + 1 < 2^(Std.UScalarTy.Usize.numBits) := by
  have h32 : 32 ≤ Std.UScalarTy.Usize.numBits := by
    show 32 ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have hsmall : i.val + 1 < (2:Nat)^32 := by norm_num; omega
  have hle : (2:Nat)^32 ≤ 2^(Std.UScalarTy.Usize.numBits) :=
    Nat.pow_le_pow_right (by norm_num) h32
  exact lt_of_lt_of_le hsmall hle

/-- The I64 modulo result by `2` is `ok` of the bit-vector signed remainder. -/
theorem mod_two_eq (x : Std.I64) :
    x % (2#i64) = ok (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) := by
  show x.rem (2#i64) = _
  unfold IScalar.rem
  rw [if_pos]; rfl

/-- The I64 modulo result by `3` is `ok` of the bit-vector signed remainder. -/
theorem mod_three_eq (x : Std.I64) :
    x % (3#i64) = ok (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) := by
  show x.rem (3#i64) = _
  unfold IScalar.rem
  rw [if_pos]; rfl

/-- The value of the mod-by-2 result equals the integer `% 2`. -/
theorem mod_two_val (x : Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64).val = x.val % 2 := by
  show (x.bv.srem ((2#i64 : Std.I64).bv)).toInt = x.val % 2
  rw [BitVec.toInt_srem]
  have h2 : ((2#i64 : Std.I64)).bv.toInt = 2 := by decide
  rw [h2]
  show x.val.tmod 2 = x.val % 2
  rw [Int.tmod_eq_emod, if_pos (Or.inl hx)]; simp

/-- The value of the mod-by-3 result equals the integer `% 3`. -/
theorem mod_three_val (x : Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64).val = x.val % 3 := by
  show (x.bv.srem ((3#i64 : Std.I64).bv)).toInt = x.val % 3
  rw [BitVec.toInt_srem]
  have h3 : ((3#i64 : Std.I64)).bv.toInt = 3 := by decide
  rw [h3]
  show x.val.tmod 3 = x.val % 3
  rw [Int.tmod_eq_emod, if_pos (Or.inl hx)]; simp

/-- Being equal to `0#i64` after mod-by-2 is the same as `% 2 = 0`. -/
theorem zero_iff_two (x : Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ↔ x.val % 2 = 0 := by
  have hv := mod_two_val x hx
  constructor
  · intro h
    have h2 : (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64).val = (0#i64 : Std.I64).val := by rw [h]
    rw [hv] at h2
    simpa using h2
  · intro h
    apply IScalar.val_eq_imp
    rw [hv]
    show x.val % 2 = (0#i64 : Std.I64).val
    simpa using h

/-- Being equal to `0#i64` after mod-by-3 is the same as `% 3 = 0`. -/
theorem zero_iff_three (x : Std.I64) (hx : 0 ≤ x.val) :
    (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ↔ x.val % 3 = 0 := by
  have hv := mod_three_val x hx
  constructor
  · intro h
    have h2 : (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64).val = (0#i64 : Std.I64).val := by rw [h]
    rw [hv] at h2
    simpa using h2
  · intro h
    apply IScalar.val_eq_imp
    rw [hv]
    show x.val % 3 = (0#i64 : Std.I64).val
    simpa using h

/-- Predicate matching `Qualifies`, stated with raw integer mod equalities so
that it can be used here (which cannot import `Specs.lean`). -/
def QualifiesInt (x : Std.I64) : Prop := x.val % 2 = 0 ∧ x.val % 3 = 0

instance (x : Std.I64) : Decidable (QualifiesInt x) := by
  unfold QualifiesInt; infer_instance

theorem body_step_in_qualifies (nums : Slice Std.I64) (i : Std.Usize)
    (hlen : nums.val.length ≤ 1000)
    (h : (i:Nat) < nums.val.length) (sum count : Std.I64)
    (hnn : 0 ≤ (nums.val.get ⟨i, h⟩).val)
    (hQ : QualifiesInt (nums.val.get ⟨i, h⟩) ↔
      ((⟨(nums.val.get ⟨i, h⟩).bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ∧
       (⟨(nums.val.get ⟨i, h⟩).bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64))
    (hq : decide (QualifiesInt (nums.val.get ⟨i, h⟩)) = true)
    (hsr : 0 ≤ sum.val) (hcr : 0 ≤ count.val)
    (hsr1 : sum.val + (nums.val.get ⟨i, h⟩).val ≤ 2^63 - 1)
    (hcr1 : count.val + 1 ≤ 2^63 - 1) :
    ∃ s c : Std.I64, ∃ n : Std.Usize,
      average_value_loop.body nums sum count i =
        ok (ControlFlow.cont (s, c, n)) ∧
        s.val = sum.val + (nums.val.get ⟨i, h⟩).val ∧
        c.val = count.val + 1 ∧
        n.val = i.val + 1 := by
  set x := nums.val.get ⟨i, h⟩ with hx
  have hidx : Slice.index_usize nums i = ok x := by
    rw [Slice.index_usize]
    rcases hopt : ((nums.val)[(i:Nat)]?) with _ | y
    · exact absurd (getElem?_pos nums.val (i:Nat) h) (by simp [hopt])
    · show ok y = ok x
      have hy : y = nums.val[(i:Nat)] := by
        have := getElem?_pos nums.val (i:Nat) h
        rw [hopt] at this
        exact (Option.some.injEq _ _ ▸ this)
      rw [hy]; rfl
  have hxnn : 0 ≤ x.val := hnn
  -- relate qualifies to the mod-zero conditions
  have hQ : QualifiesInt x ↔
      ((⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ∧
       (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64) := by
    unfold QualifiesInt
    rw [zero_iff_two x hxnn, zero_iff_three x hxnn]
  have hil : i < Slice.len nums := by simpa using h
  have hxr0 : 0 ≤ x.val := hxnn
  -- bounds for the running sums (caller must supply; here we just need range for add)
  obtain ⟨vs, hvs, hvsval⟩ := add_val sum x hsr hxnn (by omega) (by omega)
  have h1 : (1#i64 : Std.I64).val = 1 := by decide
  obtain ⟨vc, hvc, hvcval⟩ := add_val count (1#i64) hcr (by norm_num) (by omega) (by omega)
  have hiu : i.val + 1 < 2^(Std.UScalarTy.Usize.numBits) := by
    apply usize_add_one_lt_two_pow
    omega
  obtain ⟨nu, hnu, hnval⟩ := uadd_one i hiu
  unfold average_value_loop.body
  rw [if_pos hil, hidx, bind_ok, mod_two_eq x, bind_ok]
  by_cases h2 : (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64
  · -- qualifies along dimension 2
    rw [if_pos h2, mod_three_eq x, bind_ok]
    by_cases h3 : (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64
    · have hqf : QualifiesInt x := decide_eq_true_eq.mp hq
      rw [if_pos h3, hvs, bind_ok, hvc, bind_ok, hnu, bind_ok]
      refine ⟨vs, vc, nu, ?_, hvsval, by rw [hvcval, h1], hnval⟩
      simp only [bind_ok]; rfl
    · have hqf : QualifiesInt x := decide_eq_true_eq.mp hq
      have := (hQ.mp hqf).2
      exact absurd this h3
  · rw [if_neg h2]
    have hqf : QualifiesInt x := decide_eq_true_eq.mp hq
    have := (hQ.mp hqf).1
    exact absurd this h2

/-- Body step when the current element does **not** qualify. -/
theorem body_step_not_qualifies (nums : Slice Std.I64) (i : Std.Usize)
    (hlen : nums.val.length ≤ 1000)
    (h : (i:Nat) < nums.val.length) (sum count : Std.I64)
    (hnn : 0 ≤ (nums.val.get ⟨i, h⟩).val)
    (hQ : ¬ QualifiesInt (nums.val.get ⟨i, h⟩)) :
    ∃ n : Std.Usize,
      average_value_loop.body nums sum count i =
        ok (ControlFlow.cont (sum, count, n)) ∧
        n.val = i.val + 1 := by
  set x := nums.val.get ⟨i, h⟩ with hx
  have hidx : Slice.index_usize nums i = ok x := by
    rw [Slice.index_usize]
    rcases hopt : ((nums.val)[(i:Nat)]?) with _ | y
    · exact absurd (getElem?_pos nums.val (i:Nat) h) (by simp [hopt])
    · show ok y = ok x
      have hy : y = nums.val[(i:Nat)] := by
        have := getElem?_pos nums.val (i:Nat) h
        rw [hopt] at this
        exact (Option.some.injEq _ _ ▸ this)
      rw [hy]; rfl
  have hxnn : 0 ≤ x.val := hnn
  -- relate qualifies to the mod-zero conditions
  have hQiff : QualifiesInt x ↔
      ((⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ∧
       (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64) := by
    unfold QualifiesInt
    rw [zero_iff_two x hxnn, zero_iff_three x hxnn]
  have hil : i < Slice.len nums := by simpa using h
  have hiu : i.val + 1 < 2^(Std.UScalarTy.Usize.numBits) := by
    apply usize_add_one_lt_two_pow
    omega
  obtain ⟨nu, hnu, hnval⟩ := uadd_one i hiu
  unfold average_value_loop.body
  rw [if_pos hil, hidx, bind_ok, mod_two_eq x, bind_ok]
  by_cases h2 : (⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64
  · -- mod 2 = 0, look at mod 3
    rw [mod_three_eq x, bind_ok]
    by_cases h3 : (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64
    · exact absurd ((hQiff.mpr ⟨h2, h3⟩)) hQ
    · rw [if_neg h3, if_pos h2, hnu]
      refine ⟨nu, ?_, hnval⟩
      simp only [bind_ok]; rfl
  · rw [if_neg h2, hnu]
    refine ⟨nu, ?_, hnval⟩
    simp only [bind_ok]; rfl

/-- One unfolding step of `average_value_loop`. -/
theorem loop_one_step (nums : Slice Std.I64) (sum : Std.I64) (count : Std.I64)
    (i : Std.Usize) :
    average_value_loop nums sum count i =
      (do let r ← average_value_loop.body nums sum count i
          match r with
            | cont (s, c, j) => average_value_loop nums s c j
            | done (s, c) => ok (s, c)) := by
  show loop (fun (s, c, j) => average_value_loop.body nums s c j) (sum, count, i) = _
  rw [loop.eq_1]
  dsimp only
  congr 1
  funext x
  cases x <;> rfl

/-- Remaining qualifying sum/count from index `p` to the end, as a pair
`(sum, count)`. -/
def remData (nums : Slice Std.I64) (p : Nat) : Int × Nat :=
  let L := nums.val.drop p
  (((L.filter (fun x => decide (QualifiesInt x))).map (fun x : Std.I64 => x.val)).sum,
   (L.filter (fun x => decide (QualifiesInt x))).length)

/-- The remaining qualifying sum is nonnegative, given that every element is
nonnegative. -/
theorem remData_nonneg (nums : Slice Std.I64)
    (hrange : ∀ (j : Nat) (hj : j < nums.val.length), 0 ≤ (nums.val.get ⟨j, hj⟩).val)
    (p : Nat) :
    0 ≤ (remData nums p).1 ∧ 0 ≤ (remData nums p).2 := by
  have hall : ∀ z : Std.I64, z ∈ nums.val → 0 ≤ z.val := by
    intro z hz
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have : nums.val.get ⟨j, hj⟩ = z := by
      rw [← hjz]; rfl
    rw [← this]
    exact hrange j hj
  unfold remData
  dsimp only
  constructor
  · apply List.sum_nonneg
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [List.mem_filter] at hz
    exact hall z (List.mem_of_mem_drop hz.1)
  · exact Nat.zero_le _

/-- When element at index `p` qualifies, the remaining data splits off it. -/
theorem remData_step_qualifies (nums : Slice Std.I64) (p : Nat)
    (hlen : nums.val.length ≤ 1000) (h : p < nums.val.length)
    (hq : decide (QualifiesInt (nums.val.get ⟨p, h⟩)) = true) :
    remData nums p =
      ((nums.val.get ⟨p, h⟩).val + (remData nums (p + 1)).1,
       1 + (remData nums (p + 1)).2) := by
  unfold remData
  dsimp only
  have hsplit : nums.val.drop p = (nums.val[p]'h) :: nums.val.drop (p + 1) :=
    List.drop_eq_getElem_cons h
  have hget : nums.val[p]'h = nums.val.get ⟨p, h⟩ := rfl
  rw [hsplit]
  have hx : decide (QualifiesInt (nums.val[p]'h)) = true := by
    rw [hget]; exact hq
  rw [List.filter_cons, if_pos hx]
  simp only [List.map_cons, List.sum_cons, List.length_cons]
  refine Prod.ext ?_ ?_
  · show (nums.val[p]'h).val + _ = _
    rw [hget]
  · show _ + 1 = 1 + _
    omega

/-- When element at index `p` does not qualify, the remaining data is unchanged. -/
theorem remData_step_not_qualifies (nums : Slice Std.I64) (p : Nat)
    (hlen : nums.val.length ≤ 1000) (h : p < nums.val.length)
    (hq : ¬ QualifiesInt (nums.val.get ⟨p, h⟩)) :
    remData nums p = ((remData nums (p + 1)).1, (remData nums (p + 1)).2) := by
  unfold remData
  dsimp only
  have hsplit : nums.val.drop p = (nums.val[p]'h) :: nums.val.drop (p + 1) :=
    List.drop_eq_getElem_cons h
  have hget : nums.val[p]'h = nums.val.get ⟨p, h⟩ := rfl
  rw [hsplit]
  have hx : ¬ (decide (QualifiesInt (nums.val[p]'h)) = true) := by
    rw [hget]; simp only [decide_eq_true_eq]; exact hq
  rw [List.filter_cons, if_neg hx]

/-- Bounds needed for the loop computation. -/
def LoopBounds (nums : Slice Std.I64) (sum count : Std.I64) (i : Std.Usize) : Prop :=
  0 ≤ sum.val ∧ ((sum.val : ℤ) + (remData nums i).1) ≤ 2^63 - 1 ∧
  0 ≤ count.val ∧ ((count.val : ℤ) + (remData nums i).2) ≤ 2^63 - 1

/-- Main computation lemma: the loop starting at index `i` with running
`sum`/`count` terminates with the remaining qualifying data added on. -/
theorem loop_comp (nums : Slice Std.I64) (hlen : nums.val.length ≤ 1000)
    (hrange : ∀ (j : Nat) (hj : j < nums.val.length), 0 ≤ (nums.val.get ⟨j, hj⟩).val) :
    ∀ (k : Nat) (sum count : Std.I64) (i : Std.Usize) (_hlenv : i.val + k = nums.val.length)
      (_hbound : LoopBounds nums sum count i),
      ∃ s c : Std.I64,
        average_value_loop nums sum count i = ok (s, c) ∧
        s.val = sum.val + (remData nums i).1 ∧
        c.val = count.val + (remData nums i).2 := by
  intro k
  induction k with
  | zero =>
    intro sum count i hbound hlenv
    -- i.val = length, loop terminates immediately
    have hiv : i.val = nums.val.length := by omega
    have hnotlt : ¬ (i < Slice.len nums) := by
      show ¬ (i.val < nums.val.length)
      omega
    -- unfold the loop
    rw [loop_one_step]
    have hbody : average_value_loop.body nums sum count i = ok (done (sum, count)) := by
      unfold average_value_loop.body
      rw [if_neg hnotlt]
    rw [hbody]
    -- remData at length is (0,0)
    have hr0 : remData nums i = (0, 0) := by
      unfold remData
      have hd : nums.val.drop i.val = [] := by
        rw [List.drop_eq_nil_iff]; omega
      simp only [hd, List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    rw [hr0]
    refine ⟨sum, count, ?_, ?_, ?_⟩
    · simp only [bind_ok]
    · show sum.val = sum.val + (0 : Int); ring
    · show count.val = count.val + (0 : Nat); ring
  | succ k ih =>
    intro sum count i hlenv hbound
    -- i.val < length since k+1 > 0
    have hilt : i.val < nums.val.length := by omega
    have hil : i < Slice.len nums := by simpa using hilt
    -- bounds for the running values
    obtain ⟨hsr0, hsr1, hcr0, hcr1⟩ := hbound
    -- the current element
    set x := nums.val.get ⟨i.val, hilt⟩ with hxdef
    have hxnn : 0 ≤ x.val := hrange i.val hilt
    rw [loop_one_step]
    -- compute body result
    by_cases hq : decide (QualifiesInt x) = true
    · -- element qualifies
      have hQiff : QualifiesInt x ↔
          ((⟨x.bv.srem ((2#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64 ∧
           (⟨x.bv.srem ((3#i64 : Std.I64).bv)⟩ : Std.I64) = 0#i64) := by
        unfold QualifiesInt
        rw [zero_iff_two x hxnn, zero_iff_three x hxnn]
      obtain ⟨s, c, n, hbody, hsval, hcval, hnval⟩ :=
        body_step_in_qualifies nums i hlen hilt sum count hxnn hQiff hq hsr0 hcr0
          (by
            -- sum.val + x.val ≤ 2^63 - 1 : guaranteed since remData nums i.1 ≥ x.val
            have hrw : (remData nums i.val).1 = x.val + (remData nums (i.val + 1)).1 := by
              have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
              exact congrArg Prod.fst hp
            have hnn := (remData_nonneg nums hrange (i.val + 1)).1
            rw [← hxdef]
            omega)
          (by
            have hrwqn : (remData nums i.val).2 = 1 + (remData nums (i.val + 1)).2 := by
              have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
              exact congrArg Prod.snd hp
            omega)
      -- rewrite body inside the do-block
      rw [hbody]
      simp only [bind_ok]
      -- apply induction hypothesis at index n
      have hnlen : n.val + k = nums.val.length := by rw [hnval]; omega
      have hrw : (remData nums i.val).1 = x.val + (remData nums (i.val + 1)).1 := by
        have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
        exact congrArg Prod.fst hp
      have hrwn : (remData nums i.val).2 = 1 + (remData nums (i.val + 1)).2 := by
        have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
        exact congrArg Prod.snd hp
      have hnn1 := (remData_nonneg nums hrange (i.val + 1)).1
      have hnn2 := (remData_nonneg nums hrange (i.val + 1)).2
      have hsn : s.val = sum.val + x.val := hsval
      have hcn : c.val = count.val + 1 := hcval
      have hnval' : n.val = i.val + 1 := hnval
      have hnbnd : LoopBounds nums s c n := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · omega
        · -- s.val + remData nums n.val ≤ 2^63 - 1
          rw [hnval']; omega
        · omega
        · rw [hnval']; omega
      have hih := ih s c n hnlen hnbnd
      have hnv : n.val = i.val + 1 := hnval
      have hrwq : (remData nums i.val).1 = x.val + (remData nums (i.val + 1)).1 := by
        have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
        exact congrArg Prod.fst hp
      have hrwqn : (remData nums i.val).2 = 1 + (remData nums (i.val + 1)).2 := by
        have hp := remData_step_qualifies nums i.val hlen hilt (by rw [hxdef] at hq; exact hq)
        exact congrArg Prod.snd hp
      obtain ⟨s', c', heq, hs', hc'⟩ := hih
      refine ⟨s', c', heq, ?_, ?_⟩
      · rw [hs', hnv]
        omega
      · rw [hc', hnv]
        omega
    · -- element does not qualify
      have hQ : ¬ QualifiesInt x := fun h => absurd (decide_eq_true_eq.mpr h) hq
      obtain ⟨n, hbody, hnval⟩ := body_step_not_qualifies nums i hlen hilt sum count hxnn hQ
      rw [hbody]
      simp only [bind_ok]
      have hrw1 : (remData nums i.val).1 = (remData nums (i.val + 1)).1 := by
        have hp := remData_step_not_qualifies nums i.val hlen hilt hQ
        exact congrArg Prod.fst hp
      have hrw2 : (remData nums i.val).2 = (remData nums (i.val + 1)).2 := by
        have hp := remData_step_not_qualifies nums i.val hlen hilt hQ
        exact congrArg Prod.snd hp
      have hnlen : n.val + k = nums.val.length := by rw [hnval]; omega
      have hnv : n.val = i.val + 1 := hnval
      have hnbnd : LoopBounds nums sum count n := by
        refine ⟨hsr0, ?_, hcr0, ?_⟩
        · rw [hnv]; omega
        · rw [hnv]; omega
      have hih := ih sum count n hnlen hnbnd
      obtain ⟨s', c', heq, hs', hc'⟩ := hih
      rw [hnv] at hs' hc'
      refine ⟨s', c', heq, ?_, ?_⟩
      · omega
      · omega

/-- Value of the monadic I64 division when the divisor is nonzero and the
dividend is not the minimum value (so no overflow). -/
theorem div_val (x y : Std.I64) (hy : y.val ≠ 0) (hxnn : 0 ≤ x.val) :
    ∃ v : Std.I64, (x / y : Result Std.I64) = ok v ∧
      v.val = x.val / y.val := by
  refine ⟨⟨x.bv.sdiv y.bv⟩, ?_, ?_⟩
  · show Aeneas.Std.IScalar.div x y = _
    unfold Aeneas.Std.IScalar.div
    have hyne : ((y.val : ℤ) != 0) = true := by simp [hy]
    rw [if_pos hyne]
    have hminv : IScalar.min IScalarTy.I64 = -(2^63) := by
      rw [IScalar.min_def]; norm_num
    have hxmin : x.val ≠ IScalar.min IScalarTy.I64 := by
      rw [hminv]; omega
    have hcond : ¬(decide ((x.val : ℤ) = IScalar.min IScalarTy.I64) = true &&
        decide ((y.val : ℤ) = -1) = true) := by
      intro hh
      apply hxmin
      have hbool := Bool.and_eq_true_iff.mp hh
      have h1 : decide ((x.val : ℤ) = IScalar.min IScalarTy.I64) = true := hbool.1
      exact decide_eq_true_eq.mp h1
    rw [if_pos (by simpa using hcond)]
  · show (x.bv.sdiv y.bv).toInt = x.val / y.val
    have hsd := BitVec.toInt_sdiv_of_ne_or_ne x.bv y.bv
      (Or.inl (by
        intro h
        have h2 : x.bv.toInt = (BitVec.intMin 64 : BitVec 64).toInt := by rw [h]
        rw [BitVec.toInt_intMin] at h2
        norm_num at h2
        omega))
    have hxv : x.bv.toInt = x.val := rfl
    have hyv : y.bv.toInt = y.val := rfl
    rw [hxv, hyv] at hsd
    rw [hsd]
    exact Int.tdiv_eq_ediv_of_nonneg hxnn

end Aegis.AverageValue.SpecHelpers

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
  classical
  -- hrange as a Nat-indexed nonnegativity fact
  have hrange' : ∀ (j : Nat) (hj : j < nums.val.length),
      0 ≤ (nums.val.get ⟨j, hj⟩).val := by
    intro j hj
    have := hrange ⟨j, hj⟩
    exact le_trans (by norm_num) this.1
  -- remData at 0 equals (qualifyingSum, qualifyingCount)
  have hrem : (Aegis.AverageValue.SpecHelpers.remData nums 0).1 = qualifyingSum nums ∧
      (Aegis.AverageValue.SpecHelpers.remData nums 0).2 = qualifyingCount nums := by
    constructor
    · rfl
    · rfl
  -- run the composition lemma
  have hlen : nums.val.length ≤ 1000 := hlen_le
  have h0val : (0#i64 : Std.I64).val = 0 := by decide
  have huzerov : ((0#usize : Std.Usize).val : Nat) = 0 := by decide
  -- bounds on qualifyingSum and qualifyingCount
  have hcount_le : qualifyingCount nums ≤ nums.val.length := by
    unfold qualifyingCount qualifyingList
    exact List.length_filter_le _ _
  have hsum_ub : qualifyingSum nums ≤ 2^63 - 1 := by
    -- every element of the mapped list is ≤ 1000
    have hle : ∀ x : Int, x ∈ ((qualifyingList nums).map (fun y : Std.I64 => y.val)) →
        x ≤ (1000 : Int) := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      unfold qualifyingList at hy
      rw [List.mem_filter] at hy
      obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy.1
      have hget : nums.val.get ⟨j, hj⟩ = y := by rw [← hjy]; rfl
      have hb := hrange ⟨j, hj⟩
      rw [hget] at hb
      exact hb.2
    have hsum_le := List.sum_le_length_nsmul
      ((qualifyingList nums).map (fun y : Std.I64 => y.val)) (1000 : Int) hle
    have hlen_map : ((qualifyingList nums).map (fun y : Std.I64 => y.val)).length
        = qualifyingCount nums := by
      unfold qualifyingCount; simp [List.length_map]
    have hcount_le_int : (qualifyingCount nums : ℤ) ≤ 1000 := by
      have : qualifyingCount nums ≤ 1000 := le_trans hcount_le hlen_le
      exact_mod_cast this
    unfold qualifyingSum
    calc (((qualifyingList nums).map (fun y : Std.I64 => y.val))).sum
        ≤ ((qualifyingList nums).map (fun y : Std.I64 => y.val)).length • (1000 : Int) :=
          hsum_le
      _ = (qualifyingCount nums : ℤ) * 1000 := by rw [hlen_map]; simp [nsmul_eq_mul]
      _ ≤ 1000 * 1000 := by nlinarith [hcount_le_int]
      _ ≤ 2^63 - 1 := by norm_num
  have hcount_ub : (qualifyingCount nums : ℤ) ≤ 2^63 - 1 := by
    have : qualifyingCount nums ≤ 1000 := le_trans hcount_le hlen_le
    have h1000 : (1000 : ℤ) ≤ 2^63 - 1 := by norm_num
    exact le_trans (by exact_mod_cast this) h1000
  obtain ⟨s, c, hloop, hsval, hcval⟩ :=
    Aegis.AverageValue.SpecHelpers.loop_comp nums hlen hrange'
      (nums.val.length) (0#i64) (0#i64) (0#usize) (by simp) (by
        refine ⟨by rw [h0val], ?_, by rw [h0val], ?_⟩ <;>
          simp only [Aegis.AverageValue.SpecHelpers.LoopBounds, hrem.1, hrem.2,
            h0val, huzerov, Nat.zero_add] <;>
          first
            | omega
            | positivity)
  -- values: s.val = qualifyingSum, c.val = qualifyingCount
  have hsval' : s.val = qualifyingSum nums := by rw [hsval]; simp [hrem.1]
  have hcval' : c.val = qualifyingCount nums := by rw [hcval]; simp [hrem.2]
  -- the ok-value of the division
  have hCne : c ≠ (0#i64 : Std.I64) := by
    intro h
    have hv : c.val = (0#i64 : Std.I64).val := by rw [h]
    rw [hcval', h0val] at hv
    omega
  have hsnn : 0 ≤ s.val := by
    rw [hsval']
    have hnn := Aegis.AverageValue.SpecHelpers.remData_nonneg nums hrange' 0
    rw [hrem.1] at hnn
    omega
  obtain ⟨v, hvok, hvval⟩ :=
    Aegis.AverageValue.SpecHelpers.div_val s c (by rw [hcval']; omega) hsnn
  refine ⟨v, ?_, ?_⟩
  · -- the function result
    show Aegis.AverageValue.average_value nums = ok v
    unfold Aegis.AverageValue.average_value
    rw [hloop]
    simp only [bind_ok]
    show (if c = 0#i64 then ok (0#i64 : Std.I64) else s / c) = ok v
    rw [if_neg hCne, hvok]
  · -- the division decomposition
    refine ⟨qualifyingSum nums % (qualifyingCount nums : Int), ?_, ?_, ?_⟩
    · exact Int.emod_nonneg _ (by positivity)
    · exact Int.emod_lt_of_pos _ (by exact_mod_cast hC)
    · -- qualifyingSum = v.val * count + t
      rw [hvval, hsval', hcval']
      have := Int.mul_ediv_add_emod (qualifyingSum nums) (qualifyingCount nums : Int)
      linarith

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
