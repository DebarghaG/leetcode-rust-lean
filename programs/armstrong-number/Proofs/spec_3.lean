import Aegis.IsArmstrong.Code.Funs

/-
Proof of `spec_3` (armstrong-number).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsArmstrong.Helpers

/-!
Helper lemmas for the specification of `Aegis.IsArmstrong.is_armstrong`.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.IsArmstrong.Helpers

set_option maxRecDepth 4000

theorem add01 : ((0#i64 : I64) + (1#i64) : Result I64) = ok (1#i64) := rfl

/-- The value of any `I64` lies in `[cMin, cMax]`. -/
theorem val_bounds (k : I64) :
    IScalar.cMin IScalarTy.I64 ≤ k.val ∧ k.val ≤ IScalar.cMax IScalarTy.I64 := by
  have hev : k.val = k.bv.toInt := rfl
  have hlo : (-2 : ℤ) ^ (64 - 1) ≤ k.val := by rw [hev]; exact BitVec.le_toInt k.bv
  have hhi : (k.val : ℤ) < 2 ^ (64 - 1) := by rw [hev]; exact BitVec.toInt_lt (x := k.bv)
  have hcmin : IScalar.cMin IScalarTy.I64 = (-2 : ℤ) ^ (64 - 1) := by decide
  have hcmax : IScalar.cMax IScalarTy.I64 = 2 ^ (64 - 1) - 1 := by decide
  rw [hcmin, hcmax]
  exact ⟨hlo, by omega⟩

theorem one_mul (digit : I64) : ((1#i64 : I64) * digit : Result I64) = ok digit := by
  show instHMulIScalarResult.1 1#i64 digit = ok digit
  show IScalar.mul 1#i64 digit = ok digit
  unfold IScalar.mul
  show IScalar.tryMk IScalarTy.I64 (IScalar.val (1#i64) * IScalar.val digit) = ok digit
  have h1 : IScalar.val (1#i64 : I64) = 1 := by
    exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))
  rw [h1, _root_.one_mul]
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (digit.val) = true := by
    unfold IScalar.check_bounds
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    have hev : digit.val = digit.bv.toInt := rfl
    have hlo : (-2 : ℤ) ^ (64 - 1) ≤ digit.val := by
      rw [hev]; exact BitVec.le_toInt digit.bv
    have hhi : (digit.val : ℤ) < 2 ^ (64 - 1) := by
      rw [hev]; exact BitVec.toInt_lt
    rw [decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  rw [dif_pos hb]
  show Result.ok (IScalar.ofIntCore digit.val _) = ok digit
  congr 1
  apply IScalar.val_eq_imp
  exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 digit.val (val_bounds digit))

theorem add00 (k : I64) : ((0#i64 : I64) + k : Result I64) = ok k := by
  show instHAddIScalarResult.1 0#i64 k = ok k
  unfold instHAddIScalarResult
  show IScalar.add 0#i64 k = ok k
  unfold IScalar.add
  show IScalar.tryMk IScalarTy.I64 (IScalar.val (0#i64) + IScalar.val k) = ok k
  have h0 : IScalar.val (0#i64 : I64) = 0 := by
    exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0 (by decide))
  rw [h0, zero_add]
  unfold IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds IScalarTy.I64 (k.val) = true := by
    unfold IScalar.check_bounds
    rw [show IScalarTy.I64.numBits = 64 from rfl]
    have hev : k.val = k.bv.toInt := rfl
    have hlo : (-2 : ℤ) ^ (64 - 1) ≤ k.val := by
      rw [hev]; exact BitVec.le_toInt k.bv
    have hhi : (k.val : ℤ) < 2 ^ (64 - 1) := by
      rw [hev]; exact BitVec.toInt_lt
    rw [decide_eq_true_eq]
    exact ⟨hlo, hhi⟩
  rw [dif_pos hb]
  show Result.ok (IScalar.ofIntCore k.val _) = ok k
  congr 1
  apply IScalar.val_eq_imp
  exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 k.val (val_bounds k))

/-- For a 64-bit integer with `0 ≤ k < 10`, division by 10 yields `0`. -/
theorem div_val (k : I64) (hk : 0 ≤ k.val) (hk10 : k.val < 10) :
    (k / (10#i64) : Result I64) = ok (0#i64) := by
  show k.div (10#i64) = ok (0#i64)
  unfold Aeneas.Std.IScalar.div
  have c1 : ((10#i64 : I64).val != 0) = true := by decide
  have c2 : ¬(decide (k.val = IScalar.min IScalarTy.I64) && decide ((10#i64 : I64).val = -1)) = true := by
    have h : decide ((10#i64 : I64).val = -1) = false := by decide
    rw [h, Bool.and_false]; decide
  rw [if_pos c1, if_pos c2]
  congr 1
  apply IScalar.val_eq_imp
  have hrhs : (0#i64 : I64).val = 0 :=
    IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0 (of_decide_eq_true (id rfl)))
  rw [hrhs]
  have key : (k.bv.sdiv ((10#i64).bv#iscalar : IScalar IScalarTy.I64) : BitVec 64).toInt = 0 := by
    rw [BitVec.toInt_sdiv]
    have e1 : k.bv.toInt = k.val := rfl
    have e2 : (((10#i64).bv#iscalar : IScalar IScalarTy.I64) : BitVec 64).toInt = (10 : ℤ) := by decide
    rw [e1, e2]
    have hz : k.val.tdiv 10 = 0 := Int.tdiv_eq_zero_of_lt hk hk10
    rw [hz]; simp
  exact key

/-- For a 64-bit integer with `0 ≤ k < 10`, remainder mod 10 yields `k`. -/
theorem mod_val (k : I64) (hk : 0 ≤ k.val) (hk10 : k.val < 10) :
    (k % (10#i64) : Result I64) = ok k := by
  show k.rem (10#i64) = ok k
  unfold Aeneas.Std.IScalar.rem
  have c1 : ((10#i64 : I64).val != 0) = true := by decide
  rw [if_pos c1]
  congr 1
  apply IScalar.val_eq_imp
  have hlhs : (k.bv.srem ((10#i64).bv#iscalar : IScalar IScalarTy.I64) : BitVec 64).toInt = k.val := by
    rw [BitVec.toInt_srem]
    have e1 : k.bv.toInt = k.val := rfl
    have e2 : (((10#i64).bv#iscalar : IScalar IScalarTy.I64) : BitVec 64).toInt = (10 : ℤ) := by decide
    rw [e1, e2]
    exact Int.tmod_eq_of_lt hk hk10
  exact hlhs

/-- Unfold one iteration of a well-founded `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    loop body s =
      (do let r ← body s; match r with
        | ControlFlow.cont x => loop body x
        | ControlFlow.done x => ok x) := by
  conv_lhs => unfold loop
  rfl

/-- `loop0` with one digit (`1 ≤ n.val ≤ 9`) returns count `1`. -/
theorem loop0_one (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
    is_armstrong_loop0 0#i64 n = ok 1#i64 := by
  unfold is_armstrong_loop0
  rw [loop_step]
  simp only [is_armstrong_loop0.body]
  rw [if_pos (show n > 0#i64 from IScalar.lt_imp 0#i64 n h1), add01,
    div_val n (by omega) (by omega)]
  simp only [bind_ok]
  rw [loop_step]
  rw [if_neg (show ¬ ((1#i64, 0#i64).2 > 0#i64) by decide)]
  simp only [bind_ok]

/-- `loop1_loop0` computing `power * digit ^ digits`: starting from `power = 1`,
    `i = 0`, with `digits` the number of digits, returns `digit ^ digits`.
    Here specialized: for `digits = 1` it returns `digit`. -/
theorem loop1_loop0_one (digit : I64) :
    is_armstrong_loop1_loop0 1#i64 digit 1#i64 0#i64 = ok digit := by
  unfold is_armstrong_loop1_loop0
  rw [loop_step]
  simp only [is_armstrong_loop1_loop0.body]
  rw [if_pos (show (0#i64 : I64) < 1#i64 by decide), one_mul digit]
  simp only [bind_ok]
  rw [show ((0#i64 : I64) + 1#i64 : Result I64) = ok 1#i64 from add01]
  simp only [bind_ok]
  rw [loop_step]
  simp only [is_armstrong_loop1_loop0.body]
  rw [if_neg (show ¬ ((1#i64 : I64) < 1#i64) by decide)]
  simp only [bind_ok]

/-- `loop1` with one digit computes the total = n. -/
theorem loop1_one (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
    is_armstrong_loop1 1#i64 n 0#i64 = ok n := by
  unfold is_armstrong_loop1
  rw [loop_step]
  simp only [is_armstrong_loop1.body]
  rw [if_pos (show n > 0#i64 from IScalar.lt_imp 0#i64 n h1)]
  rw [mod_val n (by omega) (by omega)]
  simp only [bind_ok]
  rw [loop1_loop0_one n]
  simp only [bind_ok]
  rw [add00 n, div_val n (by omega) (by omega)]
  simp only [bind_ok]
  rw [loop_step]
  rw [if_neg (show ¬ ((0#i64 : I64) > 0#i64) by decide)]
  simp only [bind_ok]

/-- `is_armstrong` returns `ok true` for single-digit inputs. -/
theorem is_armstrong_single (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
    is_armstrong n = ok true := by
  unfold is_armstrong
  rw [loop0_one n h1 h2]
  simp only [bind_ok]
  rw [loop1_one n h1 h2]
  simp only [bind_ok]
  rfl

end Aegis.IsArmstrong.Helpers

end -- Aegis.IsArmstrong.Helpers

/-!
# Specifications of `Aegis.IsArmstrong.is_armstrong`

LeetCode problem `armstrong-number`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  set_option autoImplicit false

  namespace AegisSpec.IsArmstrong

  def IsArmstrong (m : Nat) : Prop :=
    ∃ k : Nat, 1 ≤ k ∧ 10 ^ (k - 1) ≤ m ∧ m < 10 ^ k ∧
      m = ((List.range k).map (fun i => ((m / 10 ^ i) % 10) ^ k)).sum

  def numDigits (m : Nat) : Nat := if m = 0 then 0 else Nat.log 10 m + 1

  def knownArmstrongs : List Int :=
    [1, 2, 3, 4, 5, 6, 7, 8, 9,
      153, 370, 371, 407,
      1634, 8208, 9474,
      54748, 92727, 93084,
      548834,
      1741725, 4210818, 9800817, 9926315,
      24678050, 24678051, 88593477]

  /-- The function returns a result r and does not fail; moreover, r is true if and only if n is an Armstrong number. Here n is an Armstrong number exactly when, letting k be the unique positive integer with 10^(k-1) <= n < 10^k and defining d_i = (n / 10^i) mod 10 for 0 <= i < k using integer division, one has n = sum_{i=0}^{k-1} d_i^k. In particular, r is false exactly when this equality does not hold.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_1 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
        (r = true ↔ IsArmstrong n.val.toNat) ∧
        (r = false ↔ ¬ IsArmstrong n.val.toNat) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r ∧
          (r = true ↔ IsArmstrong n.val.toNat) ∧
          (r = false ↔ ¬ IsArmstrong n.val.toNat)) := by
    sorry

  /-- The function returns a result, either true or false, and does not fail through panic, arithmetic overflow, or out-of-bounds access.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_2 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), ∃ r : Bool, Aegis.IsArmstrong.is_armstrong n = ok r) := by
    sorry

  /-- The function returns true.
    Preconditions: 1 <= n <= 9. -/
  theorem spec_3 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9) :
      Aegis.IsArmstrong.is_armstrong n = ok true :=
    Aegis.IsArmstrong.Helpers.is_armstrong_single n h1 h2

  theorem spec_3_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 9), Aegis.IsArmstrong.is_armstrong n = ok true) := by
    sorry

  /-- The function returns false.
    Preconditions: There exists an integer k with 1 <= k <= 8 such that n = 10^k. -/
  theorem spec_4 (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k) :
      Aegis.IsArmstrong.is_armstrong n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : I64) (h : ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ n.val = 10 ^ k), Aegis.IsArmstrong.is_armstrong n = ok false) := by
    sorry

  /-- Whenever the function returns true, n is one of the following integers: 1, 2, 3, 4, 5, 6, 7, 8, 9, 153, 370, 371, 407, 1634, 8208, 9474, 54748, 92727, 93084, 548834, 1741725, 4210818, 9800817, 9926315, 24678050, 24678051, 88593477.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_5 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true → n.val ∈ knownArmstrongs) := by
    sorry

  /-- Whenever the function returns true, letting k be the number of decimal digits of n, one has n <= k * 9^k.
    Preconditions: 1 <= n <= 100000000. -/
  theorem spec_6 (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000) :
      Aegis.IsArmstrong.is_armstrong n = ok true →
        n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n : I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 100000000), Aegis.IsArmstrong.is_armstrong n = ok true →
          n.val ≤ (numDigits n.val.toNat : Int) * 9 ^ numDigits n.val.toNat) := by
    sorry

  end AegisSpec.IsArmstrong
