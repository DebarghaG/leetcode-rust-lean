import Aegis.RangeBitwiseAnd.Code.Funs
import Mathlib.Data.Int.Bitwise

/-
Proof of `spec_8` (bitwise-and-of-numbers-range).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.RangeBitwiseAnd.range_bitwise_and`

LeetCode problem `bitwise-and-of-numbers-range`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.RangeBitwiseAnd

open Aegis.RangeBitwiseAnd (range_bitwise_and)
open Aegis.RangeBitwiseAnd (range_bitwise_and_loop)

open Aegis.RangeBitwiseAnd in
theorem range_bitwise_and_loop_step (l r s : Std.I64) :
    range_bitwise_and_loop l r s =
      (if l < r then
          (do let l1 ← l >>> 1#i32
              let r1 ← r >>> 1#i32
              let s1 ← s + 1#i64
              ok (ControlFlow.cont (l1, r1, s1)))
        else ok (ControlFlow.done (l, s))) >>= fun res =>
        match res with
        | ControlFlow.cont (l1, r1, s1) => range_bitwise_and_loop l1 r1 s1
        | ControlFlow.done x => ok x := by
  conv_lhs => rw [show range_bitwise_and_loop l r s
      = Aeneas.Std.loop (fun (l1, r1, s1) => range_bitwise_and_loop.body l1 r1 s1) (l, r, s) from rfl]
  unfold Aeneas.Std.loop range_bitwise_and_loop
  simp only [range_bitwise_and_loop.body]
  congr 1
  funext x
  cases x <;> rfl

/-- Termination branch: if not `l < r`, the loop returns `(l, s)`. -/
theorem range_bitwise_and_loop_done (l r s : Std.I64) (h : ¬ l < r) :
    range_bitwise_and_loop l r s = ok (l, s) := by
  rw [range_bitwise_and_loop_step]
  rw [if_neg h]
  simp

/-- Iteration branch: if `l < r` and the two right shifts and the addition succeed,
    the loop continues on the shifted state. -/
theorem range_bitwise_and_loop_cont (l r s l1 r1 s1 : Std.I64) (h : l < r)
    (hl : (l >>> 1#i32) = ok l1) (hr : (r >>> 1#i32) = ok r1)
    (hs : (s + 1#i64) = ok s1) :
    range_bitwise_and_loop l r s = range_bitwise_and_loop l1 r1 s1 := by
  rw [range_bitwise_and_loop_step]
  simp only [if_pos h]
  rw [hl, hr, hs]
  simp

open Aegis.RangeBitwiseAnd (range_bitwise_and)
open Aegis.RangeBitwiseAnd (range_bitwise_and_loop)

def bit (b : Nat) (y : Int) : Int := (y / (2 : Int) ^ b) % 2

/-- If `y` is a multiple of `2^(c)` then `bit b y = 0` for all `b < c`. -/
theorem bit_eq_zero_of_multiple (b c : Nat) (M : Int) (hb : b < c) :
    bit b (M * 2 ^ c) = 0 := by
  unfold bit
  have hdvd : (2 : Int) ^ (b + 1) ∣ M * 2 ^ c := by
    refine Dvd.dvd.mul_left ?_ _
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : M * 2 ^ c = (2 * k) * 2 ^ b := by
    rw [hk]; ring
  rw [hk2, Int.mul_ediv_cancel _ (by positivity)]
  simp

/-- Dividing then multiplying back by a power of two clears the low bits:
    `bit b ((y / 2^c) * 2^c) = bit b y` for `b ≥ c`. -/
theorem bit_div_mul_pow (b c : Nat) (y : Int) (hb : c ≤ b) :
    bit b ((y / 2 ^ c) * 2 ^ c) = bit b y := by
  unfold bit
  have hpow : (2 : Int) ^ b = 2 ^ (b - c) * 2 ^ c := by
    rw [← pow_add]; congr 1; omega
  have h1 : (y / 2 ^ c) * 2 ^ c / 2 ^ b = (y / 2 ^ c) / 2 ^ (b - c) := by
    rw [hpow, Int.mul_ediv_mul_of_pos_left _ _ (by positivity)]
  have h2 : (y / 2 ^ c) / 2 ^ (b - c) = y / 2 ^ b := by
    rw [Int.ediv_ediv_of_nonneg (by positivity)]
    congr 1
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]

/-- Bridge between `bit` on a nonnegative integer and `Nat.testBit`. -/
theorem bit_eq_toNat_testBit (b : Nat) (y : Int) (hy : 0 ≤ y) :
    bit b y = (Nat.testBit y.toNat b).toNat := by
  unfold bit
  have hyn : (y.toNat : Int) = y := Int.toNat_of_nonneg hy
  have : y / 2 ^ b = (y.toNat / 2 ^ b : Nat) := by
    rw [← hyn]; push_cast; rfl
  rw [this]
  have := Nat.toNat_testBit y.toNat b
  omega

/-- If two nonnegative integers agree on all bits at positions `≥ k`, their
    quotients by `2^k` are equal. -/
theorem eq_div_of_bit_eq (k : Nat) (a c : Int) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ b : Nat, bit (k + b) a = bit (k + b) c) :
    a / 2 ^ k = c / 2 ^ k := by
  have key : ∀ b : Nat, Nat.testBit (a.toNat / 2 ^ k) b = Nat.testBit (c.toNat / 2 ^ k) b := by
    intro b
    have hkn : Nat.testBit (a.toNat / 2 ^ k) b = Nat.testBit a.toNat (b + k) :=
      Nat.testBit_div_two_pow a.toNat b (n := k)
    have hkn2 : Nat.testBit (c.toNat / 2 ^ k) b = Nat.testBit c.toNat (b + k) :=
      Nat.testBit_div_two_pow c.toNat b (n := k)
    rw [hkn, hkn2]
    have ea : bit (k + b) a = (Nat.testBit a.toNat (k + b)).toNat :=
      bit_eq_toNat_testBit (k + b) a ha
    have ec : bit (k + b) c = (Nat.testBit c.toNat (k + b)).toNat :=
      bit_eq_toNat_testBit (k + b) c hc
    have heq := h b
    rw [ea, ec] at heq
    have hcomm : k + b = b + k := by ring
    rw [hcomm] at heq
    cases ha' : Nat.testBit a.toNat (b + k) <;>
      cases hc' : Nat.testBit c.toNat (b + k) <;> simp_all
  have hnat : a.toNat / 2 ^ k = c.toNat / 2 ^ k :=
    Nat.eq_of_testBit_eq key
  have hcast : ((a.toNat / 2 ^ k : Nat) : Int) = ((c.toNat / 2 ^ k : Nat) : Int) := by
    exact_mod_cast hnat
  have ha2 : (a.toNat : Int) = a := Int.toNat_of_nonneg ha
  have hc2 : (c.toNat : Int) = c := Int.toNat_of_nonneg hc
  have hdiv : ((a.toNat / 2 ^ k : Nat) : Int) = a / 2 ^ k := by
    rw [← ha2]; push_cast; rfl
  have hdiv2 : ((c.toNat / 2 ^ k : Nat) : Int) = c / 2 ^ k := by
    rw [← hc2]; push_cast; rfl
  rw [hdiv, hdiv2] at hcast
  exact hcast

/-- Shifting the bit position of a quotient by a power of two. -/
theorem bit_div_shift (b j : Nat) (y : Int) :
    bit b (y / 2 ^ j) = bit (b + j) y := by
  unfold bit
  rw [Int.ediv_ediv_of_nonneg (by positivity : (0:Int) ≤ 2 ^ j), ← pow_add]
  congr 2
  ring

/-- If two nonnegative integers agree above position `p` and differ at `p` with
    `a` having a `0` and `c` a `1`, then `a < c`. -/
theorem lt_of_bits (p : Nat) (a c : Int) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp0 : bit p a = 0) (hp1 : bit p c = 1) (habove : ∀ b, p < b → bit b a = bit b c) :
    a < c := by
  have hkey : a.toNat < c.toNat := by
    apply Nat.lt_of_testBit p
    · -- testBit a.toNat p = false
      have hbeq := bit_eq_toNat_testBit p a ha
      rw [hp0] at hbeq
      have : (Nat.testBit a.toNat p).toNat = 0 := by exact_mod_cast hbeq.symm
      rcases hb : Nat.testBit a.toNat p with _ | _
      · rfl
      · rw [hb] at this; simp at this
    · -- testBit c.toNat p = true
      have hbeq := bit_eq_toNat_testBit p c hc
      rw [hp1] at hbeq
      have : (Nat.testBit c.toNat p).toNat = 1 := by exact_mod_cast hbeq.symm
      rcases hb : Nat.testBit c.toNat p with _ | _
      · rw [hb] at this; simp at this
      · rfl
    · -- bits above agree
      intro j hj
      have hae := bit_eq_toNat_testBit j a ha
      have hce := bit_eq_toNat_testBit j c hc
      have heq := habove j hj
      rw [hae, hce] at heq
      rcases hba : Nat.testBit a.toNat j with _ | _ <;>
        rcases hbc : Nat.testBit c.toNat j with _ | _ <;>
          first | rfl | (rw [hba, hbc] at heq; simp at heq)
  calc a = (a.toNat : Int) := (Int.toNat_of_nonneg ha).symm
    _ < (c.toNat : Int) := by exact_mod_cast hkey
    _ = c := Int.toNat_of_nonneg hc

def IsBitwiseAndOfRange (l r v : Int) : Prop :=
  ∀ b : Nat, bit b v = 1 ↔ ∀ x : Int, l ≤ x → x ≤ r → bit b x = 1

/-! ## API lemmas for `Aeneas.Std.I64` scalars

The function is computed over Aeneas's scalar type `Std.I64 = IScalar IScalarTy.I64`,
whose arithmetic operations live in the `Result` monad. We establish here the
fundamental bridge: for values within the valid range, every operation behaves as
ordinary integer arithmetic on `.val`. -/

namespace Dev.I64

open Aeneas.Std

/-- The bit-width of `I64`. -/
theorem numBits_I64 : (IScalarTy.I64).numBits = 64 := rfl

/-- `check_bounds` for `I64` is the decide of the bound conjunction. -/
theorem check_bounds_eq (n : Int) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 n =
      decide (-2 ^ (64 - 1) ≤ n ∧ n < 2 ^ (64 - 1)) := rfl

/-- The value of `ofIntCore` for a nonnegative in-range integer is that integer. -/
theorem val_ofIntCore (n : Int) (hn0 : 0 ≤ n)
    (hlo : -2 ^ (IScalarTy.I64.numBits - 1) ≤ n)
    (hhi : n < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore n ⟨hlo, hhi⟩).val = n := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  have hhi' : n < 2 ^ 63 := by rw [hnb] at hhi; exact hhi
  unfold IScalar.ofIntCore IScalar.val
  simp only []
  -- goal: { toFin := ⟨(n % 2 ^ numBits).toNat, _⟩ }.toInt = n
  set v : Nat := (n % 2 ^ 64).toNat with hv
  have hlt : n < 2 ^ 64 := by linarith
  have hmod : n % 2 ^ 64 = n := Int.emod_eq_of_lt hn0 hlt
  have hvval : (v : Int) = n := by rw [hv, hmod, Int.toNat_of_nonneg hn0]
  have hvrange : 2 * v < 2 ^ 64 := by
    have hint : (2 * v : Int) < 2 ^ 64 := by rw [hvval]; nlinarith
    exact_mod_cast hint
  have key : ∀ (pf : v < 2 ^ 64),
      ({ toFin := ⟨v, pf⟩ } : BitVec 64).toInt = n := by
    intro pf
    have htn : ({ toFin := ⟨v, pf⟩ } : BitVec 64).toNat = v := rfl
    rw [BitVec.toInt_eq_toNat_of_lt hvrange, htn, hvval]
  exact key _

/-- The bounds check for a value in `[0, 2^63)` succeeds. -/
theorem check_bounds_of_range (n : Int)
    (hlo : 0 ≤ n) (hhi : n < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 n = true := by
  rw [check_bounds_eq, decide_eq_true_eq]
  have hpow : (0:Int) ≤ 2 ^ (64 - 1) := by positivity
  refine ⟨by linarith, by simpa using hhi⟩

/-- For an in-range nonnegative integer, `tryMk` produces a scalar whose value is that integer. -/
theorem tryMk_val (n : Int) (hn0 : 0 ≤ n) (hhi : n < 2 ^ 63) :
    ∃ z : Std.I64, Aeneas.Std.IScalar.tryMk IScalarTy.I64 n = ok z ∧ z.val = n := by
  have hpow : (0:Int) ≤ 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
  refine ⟨Aeneas.Std.IScalar.ofIntCore n ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith
  · simpa using hhi
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 n = true :=
      check_bounds_of_range n hn0 hhi
    simp only [hb, _root_.dite_true]
    rfl
  · have hpow : (0:Int) ≤ 2 ^ (IScalarTy.I64.numBits - 1) := by positivity
    exact val_ofIntCore n hn0 (by linarith) (by simpa using hhi)

/-- Adding two in-range nonnegative scalars gives a result whose value is the sum. -/
theorem add_val (x y : Std.I64)
    (hx0 : 0 ≤ x.val) (hy0 : 0 ≤ y.val) (hsum : x.val + y.val < 2 ^ 63) :
    ∃ z : Std.I64, (x + y) = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := tryMk_val (x.val + y.val) (by linarith) (by linarith)
  refine ⟨z, ?_, hzv⟩
  show Aeneas.Std.IScalar.add x y = ok z
  unfold Aeneas.Std.IScalar.add
  rw [show (↑x + ↑y : Int) = x.val + y.val from rfl]
  exact hz

/-- Value of a right shift by one for a scalar. -/
theorem shiftRight_one_val (x : Std.I64) :
    ∃ z : Std.I64, (x >>> 1#i32) = ok z ∧ z.val = x.val / 2 := by
  refine ⟨⟨x.bv.sshiftRight 1⟩, ?_, ?_⟩
  · show HShiftRight.hShiftRight x (1#i32) = ok _
    unfold HShiftRight.hShiftRight Aeneas.Std.instHShiftRightIScalarResult
      Aeneas.Std.IScalar.shiftRight_IScalar Aeneas.Std.IScalar.shiftRight
    simp only []
    split
    · split
      · rfl
      · rename_i h; exact absurd (by simp [numBits_I64]) h
    · rename_i h; exact absurd (by norm_num) h
  · show (x.bv.sshiftRight 1).toInt = x.val / 2
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    norm_num

/-- Value of a left shift by a scalar, given the result does not overflow. -/
theorem shiftLeft_val (x : Std.I64) (s : Std.I64) (hs0 : 0 ≤ s.val) (hx0 : 0 ≤ x.val)
    (hslt : s.toNat < 64)
    (hk : (x.bv.toNat) <<< s.toNat < 2 ^ 63) :
    ∃ z : Std.I64, (x <<< s) = ok z ∧ z.val = x.val * 2 ^ s.toNat := by
  refine ⟨⟨x.bv <<< s.toNat⟩, ?_, ?_⟩
  · show HShiftLeft.hShiftLeft x s = ok _
    unfold HShiftLeft.hShiftLeft Aeneas.Std.instHShiftLeftIScalarResult
      Aeneas.Std.IScalar.shiftLeft_IScalar Aeneas.Std.IScalar.shiftLeft
    simp only []
    split
    · split
      · rfl
      · rename_i h; exact absurd (by show s.toNat < (IScalarTy.I64).numBits; rw [numBits_I64]; exact hslt) h
    · rename_i h; exact absurd hs0 h
  · show (x.bv <<< s.toNat).toInt = x.val * 2 ^ s.toNat
    have htn : (x.bv <<< s.toNat).toNat = x.bv.toNat <<< s.toNat := by
      rw [BitVec.toNat_shiftLeft]
      exact Nat.mod_eq_of_lt (by omega)
    have hr : 2 * (x.bv <<< s.toNat).toNat < 2 ^ 64 := by
      rw [htn]; omega
    rw [BitVec.toInt_eq_toNat_of_lt hr, htn]
    show ((x.bv.toNat : Int) <<< s.toNat) = x.val * 2 ^ s.toNat
    rw [Int.shiftLeft_eq']
    have hv : (x.bv.toNat : Int) = x.val := by
      show (x.bv.toNat : Int) = x.bv.toInt
      have hb : 2 * x.bv.toNat < 2 ^ 64 := BitVec.toInt_pos_iff.mp hx0
      exact (BitVec.toInt_eq_toNat_of_lt hb).symm
    rw [hv]; push_cast; ring

/-- For an in-range nonnegative scalar, the `toNat` of its bit vector is its value. -/
theorem bv_toNat_val (z : Std.I64) (hz : 0 ≤ z.val) : z.bv.toNat = z.val := by
  have hb : 2 * z.bv.toNat < 2 ^ 64 := BitVec.toInt_pos_iff.mp hz
  have : (z.bv.toNat : Int) = z.bv.toInt := (BitVec.toInt_eq_toNat_of_lt hb).symm
  exact_mod_cast this

theorem lt_iff_val_lt (l r : Std.I64) : l < r ↔ l.val < r.val := by
  rfl

theorem eq_iff_val_eq (l r : Std.I64) : l = r ↔ l.val = r.val := by
  constructor
  · intro h; rw [h]
  · intro h
    exact IScalar.val_eq_imp l r h

/-- One iteration of the loop from an in-range nonnegative state with `l < r`:
    it continues on shifted values. -/
theorem loop_one_step (l r s : Std.I64) (hs0 : 0 ≤ s.val) (hsum : s.val + 1 < 2 ^ 63)
    (hlt : l.val < r.val) :
    ∃ l1 r1 s1 : Std.I64,
      range_bitwise_and_loop l r s = range_bitwise_and_loop l1 r1 s1 ∧
      l1.val = l.val / 2 ∧ r1.val = r.val / 2 ∧ s1.val = s.val + 1 := by
  obtain ⟨l1, hl1, hl1v⟩ := shiftRight_one_val l
  obtain ⟨r1, hr1, hr1v⟩ := shiftRight_one_val r
  obtain ⟨s1, hs1, hs1v⟩ := add_val s (1#i64) hs0 (by norm_num) hsum
  refine ⟨l1, r1, s1, ?_, hl1v, hr1v, ?_⟩
  · apply range_bitwise_and_loop_cont l r s l1 r1 s1 hlt hl1 hr1
    exact hs1
  · exact hs1v

/-- Iteration of the loop: if the loop runs for `k` steps (meaning `l.val/2^j < r.val/2^j`
    for all `j < k`) and then stops at step `k` (where the shifted values are equal),
    the result is `ok (L, sfinal)` with `L.val = l.val / 2^k` and `sfinal.val = s.val + k`. -/
theorem loop_iter (l r s : Std.I64) (k : Nat)
    (hl0 : 0 ≤ l.val) (hr0 : 0 ≤ r.val) (hrb : r.val < 2 ^ 63)
    (hs0 : 0 ≤ s.val) (hsb : s.val + k < 2 ^ 63)
    (hcont : ∀ j, j < k → l.val / 2 ^ j < r.val / 2 ^ j)
    (hstop : l.val / 2 ^ k = r.val / 2 ^ k) :
    ∃ L sfinal : Std.I64,
      range_bitwise_and_loop l r s = ok (L, sfinal) ∧
      L.val = l.val / 2 ^ k ∧ sfinal.val = s.val + k := by
  induction k generalizing l r s with
  | zero =>
    -- at step 0, values equal, loop terminates immediately
    have heq : l.val = r.val := by simpa using hstop
    have hnlt : ¬ l < r := by
      intro hlt; rw [lt_iff_val_lt] at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
    refine ⟨l, s, ?_, by simp, by simp⟩
    rw [range_bitwise_and_loop_done l r s hnlt]
  | succ k ih =>
    -- step 0: l < r, continue
    have hlt0 : l.val < r.val := by
      have h := hcont 0 (Nat.zero_lt_succ k)
      simpa [pow_zero] using h
    have hsum : s.val + 1 < 2 ^ 63 := by omega
    obtain ⟨l1, r1, s1, hstep, hl1v, hr1v, hs1v⟩ := loop_one_step l r s hs0 hsum hlt0
    -- bounds for the recursive state
    have hl10 : 0 ≤ l1.val := by rw [hl1v]; exact Int.ediv_nonneg hl0 (by norm_num)
    have hr10 : 0 ≤ r1.val := by rw [hr1v]; exact Int.ediv_nonneg hr0 (by norm_num)
    have hr1b : r1.val < 2 ^ 63 := by rw [hr1v]; calc r.val / 2 ≤ r.val := Int.ediv_le_self 2 hr0
              _ < 2 ^ 63 := hrb
    have hs10 : 0 ≤ s1.val := by rw [hs1v]; omega
    have hs1b : s1.val + k < 2 ^ 63 := by rw [hs1v]; omega
    -- the cont hypotheses for the recursive call
    have hcomb : ∀ (j : Nat) (y : Int), y / 2 / 2 ^ j = y / 2 ^ (j + 1) := by
      intro j y
      rw [Int.ediv_ediv_of_nonneg (by positivity : (0:Int) ≤ 2), ← pow_succ']
    have hcont' : ∀ j, j < k → l1.val / 2 ^ j < r1.val / 2 ^ j := by
      intro j hj
      rw [hl1v, hr1v, hcomb j, hcomb j]
      apply hcont
      omega
    have hstop' : l1.val / 2 ^ k = r1.val / 2 ^ k := by
      rw [hl1v, hr1v, hcomb k, hcomb k]
      exact hstop
    obtain ⟨L, sfinal, hL, hLv, hsfv⟩ := ih l1 r1 s1 hl10 hr10 hr1b hs10 hs1b hcont' hstop'
    refine ⟨L, sfinal, ?_, ?_, ?_⟩
    · rw [hstep, hL]
    · -- L.val = l.val / 2^(k+1); hLv gives L.val = l1.val/2^k = (l.val/2)/2^k
      show L.val = l.val / 2 ^ (k + 1)
      rw [hLv, hl1v, Int.ediv_ediv_of_nonneg (by positivity : (0:Int) ≤ 2), ← pow_succ']
    · -- sfinal.val = s.val + (k+1); from recursion sfinal.val = s1.val + k = s.val + 1 + k
      rw [hsfv, hs1v]; push_cast; ring

end Dev.I64

/-- Whenever the function returns a result r, r is the unique non-negative integer such that, for every integer b >= 0, bit_b(r) = 1 if and only if bit_b(x) = 1 for every integer x with left <= x <= right, where bit_b(y) = (y div 2^b) mod 2 for y >= 0. Equivalently, r is the bitwise AND of all integers in the inclusive range [left, right].
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_1 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ IsBitwiseAndOfRange left.val right.val r.val ∧
      ∀ v : Int, 0 ≤ v → IsBitwiseAndOfRange left.val right.val v → v = r.val) := by
  sorry

/-- For every pair (left, right) satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_2 (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647) :
    ∃ r : Std.I64, range_bitwise_and left right = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (left right : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647), ∃ r : Std.I64, range_bitwise_and left right = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r <= left, and therefore r <= right.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_3 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    0 ≤ r.val ∧ r.val ≤ left.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), 0 ≤ r.val ∧ r.val ≤ left.val) := by
  sorry

/-- Whenever the function returns a result r and left = right, r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_4 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right) :
    r = left := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_eq : left = right), r = left) := by
  sorry

/-- Whenever the function returns a result r and there exists an integer k >= 0 such that left = 2^k and right < 2^(k+1), then r = left.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_5 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)) :
    r = left := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (k : Nat)
    (h_pow : left.val = (2 : Int) ^ k) (h_lt : right.val < (2 : Int) ^ (k + 1)), r = left) := by
  sorry

/-- Whenever the function returns a result r, there exists an integer k >= 0 such that r = (left div 2^k) * 2^k; that is, r is obtained from left by clearing all bits below some bit position.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_6 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∃ k : Nat, r.val = (left.val / (2 : Int) ^ k) * (2 : Int) ^ k) := by
  sorry

/-- Whenever the function returns a result r, r is a bitwise subset of both endpoints: (r bitwise AND left) = r and (r bitwise AND right) = r.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_7 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), Int.land r.val left.val = r.val ∧ Int.land r.val right.val = r.val) := by
  sorry

/-- Whenever the function returns a result r and left < right, let h be the largest bit position at which left and right differ, i.e. bit_h(left) != bit_h(right) and bit_b(left) = bit_b(right) for every b > h, where bit_b(y) = (y div 2^b) mod 2. Then bit_b(r) = bit_b(left) for every b > h, and bit_b(r) = 0 for every b <= h.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_8 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val) :
    (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0 := by
  set la := left.val with hla
  set rb := right.val with hrb
  -- top differing bit: left has 0, right has 1
  have hla01 : bit h la = 0 ∨ bit h la = 1 := by unfold bit; omega
  have hrb01 : bit h rb = 0 ∨ bit h rb = 1 := by unfold bit; omega
  have hbit : bit h la = 0 ∧ bit h rb = 1 := by
    rcases hla01 with hl0 | hl1 <;> rcases hrb01 with hr0 | hr1
    · exact absurd (by rw [hl0, hr0]) h_diff
    · exact ⟨hl0, hr1⟩
    · -- bit h la = 1, bit h rb = 0: contradiction via lt_of_bits giving rb < la
      exfalso
      have hrb_lt : rb < la :=
        lt_of_bits h rb la (h_left.trans h_order) h_left hr0 hl1 (fun b hb => (h_max b hb).symm)
      omega
    · exact absurd (by rw [hl1, hr1]) h_diff
  obtain ⟨hla0, hrb1⟩ := hbit
  -- the top differing bit is below position 31 since both endpoints are small
  have hh31 : h < 31 := by
    by_contra hh
    push_neg at hh
    have hla_eq : bit h la = 0 := by
      unfold bit
      have hlt : la < 2 ^ h := by
        have : la < 2 ^ 31 := by have := h_lt; omega
        calc la < 2 ^ 31 := this
          _ ≤ 2 ^ h := by apply pow_le_pow_right₀ (by norm_num) hh
      have : la / 2 ^ h = 0 := Int.ediv_eq_zero_of_lt h_left hlt
      rw [this]; simp
    have hrb_eq : bit h rb = 0 := by
      unfold bit
      have hlt : rb < 2 ^ h := by
        have : rb < 2 ^ 31 := by have := h_right; omega
        calc rb < 2 ^ 31 := this
          _ ≤ 2 ^ h := by apply pow_le_pow_right₀ (by norm_num) hh
      have : rb / 2 ^ h = 0 := Int.ediv_eq_zero_of_lt (h_left.trans h_order) hlt
      rw [this]; simp
    exact h_diff (by rw [hla_eq, hrb_eq])
  -- equality of high halves
  have hstop : la / 2 ^ (h + 1) = rb / 2 ^ (h + 1) := by
    apply eq_div_of_bit_eq (h + 1) la rb h_left (h_left.trans h_order)
    intro j
    exact h_max (h + 1 + j) (by omega)
  -- strict inequality for all j ≤ h
  have hcont : ∀ j, j < h + 1 → la / 2 ^ j < rb / 2 ^ j := by
    intro j hj
    have hjle : j ≤ h := by omega
    apply lt_of_bits (h - j) (la / 2 ^ j) (rb / 2 ^ j)
      (Int.ediv_nonneg h_left (by positivity))
      (Int.ediv_nonneg (h_left.trans h_order) (by positivity))
    · -- bit (h-j) (la/2^j) = bit h la = 0
      rw [bit_div_shift]
      have : h - j + j = h := by omega
      rw [this]; exact hla0
    · rw [bit_div_shift]
      have : h - j + j = h := by omega
      rw [this]; exact hrb1
    · intro b hb
      rw [bit_div_shift, bit_div_shift]
      exact h_max (b + j) (by omega)
  -- run the loop iteration
  obtain ⟨L, sfinal, hloop, hLv, hsfv⟩ := Dev.I64.loop_iter left right (0#i64) (h + 1)
    h_left (h_left.trans h_order) (by have := h_right; have := h_lt; omega)
      (by norm_num)
      (by
        have h0 : (0#i64).val = 0 := by norm_num
        have hh := hh31
        show (0#i64).val + ((h + 1 : Nat) : Int) < 2 ^ 63
        rw [h0]
        push_cast
        omega) hcont hstop
  -- bounds on L and sfinal
  have hL0 : 0 ≤ L.val := by rw [hLv]; exact Int.ediv_nonneg h_left (by positivity)
  have hLb : L.val < 2 ^ 63 := by
    rw [hLv]
    calc la / 2 ^ (h + 1) ≤ la := Int.ediv_le_self _ h_left
      _ < 2 ^ 63 := by have := h_lt; omega
  have hsfin : sfinal.val = h + 1 := by rw [hsfv]; simp
  have hsfinal0 : 0 ≤ sfinal.val := by rw [hsfin]; positivity
  have hsftn : sfinal.toNat = h + 1 := by
    have h1 : ((sfinal.toNat : Int)) = sfinal.val := Int.toNat_of_nonneg hsfinal0
    omega
  -- the result value
  have hval : r.val = (la / 2 ^ (h + 1)) * 2 ^ (h + 1) := by
    unfold range_bitwise_and at h_res
    rw [hloop] at h_res
    -- h_res : (do let (l1,s) ← ok (L,sfinal); ok (l1 <<< s)) = ok r
    have hoverflow : (L.bv.toNat) <<< sfinal.toNat < 2 ^ 63 := by
      have hLt : (L.bv.toNat : Int) = L.val := Dev.I64.bv_toNat_val L hL0
      have hsft : sfinal.toNat = h + 1 := by
        have : sfinal.val = (h + 1 : Nat) := hsfin
        omega
      rw [hsft]
      -- L.bv.toNat <<< (h+1) = L.bv.toNat * 2^(h+1) ≤ la < 2^63
      have hnat : L.bv.toNat = L.val.toNat := by
        have hh : ((L.bv.toNat : Int)) = (L.val.toNat : Int) := by rw [hLt, Int.toNat_of_nonneg hL0]
        exact_mod_cast hh
      have hkey : L.bv.toNat <<< (h + 1) = L.bv.toNat * 2 ^ (h + 1) :=
        Nat.shiftLeft_eq_mul_pow _ _
      have hle : L.val * 2 ^ (h + 1) ≤ la := by
        rw [hLv]
        have hpow : (0:Int) < 2 ^ (h + 1) := by positivity
        have hmul := Int.ediv_mul_le la (b := (2:Int) ^ (h + 1)) (ne_of_gt hpow)
        exact hmul
      have hla : la < 2 ^ 63 := by have := h_lt; omega
      have hbound : L.val.toNat * 2 ^ (h + 1) < 2 ^ 63 := by
        have hint : ((L.val.toNat * 2 ^ (h + 1) : Nat) : Int) < ((2 ^ 63 : Nat) : Int) := by
          push_cast
          rw [Int.toNat_of_nonneg hL0]
          calc L.val * 2 ^ (h + 1) ≤ la := hle
            _ < 2 ^ 63 := hla
        exact_mod_cast hint
      calc L.bv.toNat <<< (h + 1) = L.bv.toNat * 2 ^ (h + 1) := hkey
        _ = L.val.toNat * 2 ^ (h + 1) := by rw [hnat]
        _ < 2 ^ 63 := hbound
    obtain ⟨zv, hzv_eq, hzv_val⟩ := Dev.I64.shiftLeft_val L sfinal
      hsfinal0 hL0 (by rw [hsftn]; omega) hoverflow
    -- h_res reduces to (L <<< sfinal) = ok r, and shiftLeft_val : L <<< sfinal = ok zv
    have hres2 : (L <<< sfinal) = ok r := by
      have hred : (do let (l, shift) ← ok (L, sfinal); l <<< shift) = (L <<< sfinal) := by
        simp
      rw [← hred]; exact h_res
    have hzv_r : zv = r := by
      have heq : (ok zv : Result (Std.I64)) = ok r := by rw [← hzv_eq]; exact hres2
      rw [Result.ok.injEq] at heq
      exact heq
    rw [← hzv_r, hzv_val, hLv, hsftn]
  -- conclude
  constructor
  · intro b hb
    rw [hval]
    exact bit_div_mul_pow b (h + 1) la (by omega)
  · intro b hb
    rw [hval]
    exact bit_eq_zero_of_multiple b (h + 1) (la / 2 ^ (h + 1)) (by omega)

theorem spec_8_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) (h_lt : left.val < right.val) (h : Nat)
    (h_diff : bit h left.val ≠ bit h right.val)
    (h_max : ∀ b : Nat, h < b → bit b left.val = bit b right.val), (∀ b : Nat, h < b → bit b r.val = bit b left.val) ∧
      ∀ b : Nat, b ≤ h → bit b r.val = 0) := by
  sorry

/-- For every integer m with left <= m < right, whenever the function returns r on (left, right), r1 on (left, m), and r2 on (m+1, right), it holds that r = r1 bitwise AND r2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_9 (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2) :
    r.val = Int.land r1.val r2.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (left right m m1 r r1 r2 : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_m_left : left.val ≤ m.val) (h_m_right : m.val < right.val)
    (h_m1 : m1.val = m.val + 1)
    (h_res : range_bitwise_and left right = ok r)
    (h_res1 : range_bitwise_and left m = ok r1)
    (h_res2 : range_bitwise_and m1 right = ok r2), r.val = Int.land r1.val r2.val) := by
  sorry

/-- For all integers a and b with left <= a <= b <= right, whenever the function returns r on (left, right) and s on (a, b), it holds that (r bitwise AND s) = r; in particular r <= s.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_10 (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s) :
    Int.land r.val s.val = r.val ∧ r.val ≤ s.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (left right a b r s : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_a : left.val ≤ a.val) (h_ab : a.val ≤ b.val) (h_b : b.val ≤ right.val)
    (h_res : range_bitwise_and left right = ok r)
    (h_res' : range_bitwise_and a b = ok s), Int.land r.val s.val = r.val ∧ r.val ≤ s.val) := by
  sorry

/-- Whenever the function returns a result r, for every bit position b >= 0, if bit_b(r) = 0 then there exists an integer x with left <= x <= right such that bit_b(x) = 0, where bit_b(y) = (y div 2^b) mod 2.
  Preconditions: 0 <= left <= right <= 2147483647. -/
theorem spec_11 (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r) :
    ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (left right r : Std.I64)
    (h_left : 0 ≤ left.val) (h_order : left.val ≤ right.val) (h_right : right.val ≤ 2147483647)
    (h_res : range_bitwise_and left right = ok r), ∀ b : Nat, bit b r.val = 0 → ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧ bit b x = 0) := by
  sorry

end AegisSpec.RangeBitwiseAnd
