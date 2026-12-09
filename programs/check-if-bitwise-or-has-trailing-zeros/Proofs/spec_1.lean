import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_1` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.SpecHelpers

/-!
# Characterization of `has_trailing_zeros`

We prove that `has_trailing_zeros nums = ok (even_count ≥ 2)` where `even_count`
is the number of indices `k` with `nums.val[k]!` even.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.SpecHelpers

/-- The body's parity test on `a` is equivalent to `a.val` being even. -/
theorem parity_iff (a : Std.I64) :
    ((a % (2#i64) : Result Std.I64) = ok (0#i64)) ↔ (∃ k : Int, a.val = 2 * k) := by
  have hmod : (a % (2#i64) : Result Std.I64)
      = ok (IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)) := by
    unfold Aeneas.Std.instHModIScalarResult Aeneas.Std.IScalar.rem
    norm_num
  rw [hmod]
  have hval : ((IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)).val) = a.val.tmod 2 := by
    show (a.bv.srem (2#i64).bv).toInt = a.val.tmod 2
    rw [BitVec.toInt_srem]
    have h2 : ((2#i64 : Std.I64)).bv.toInt = 2 := by decide
    rw [h2]; rfl
  have key : (ok (IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)) = ok (0#i64))
      ↔ a.val.tmod 2 = 0 := by
    constructor
    · intro h
      rw [Result.ok.injEq] at h
      have hv : (IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)).val = (0#i64).val :=
        congrArg Aeneas.Std.IScalar.val h
      rw [hval] at hv
      exact hv
    · intro h
      apply congrArg (fun v => ok v)
      apply IScalar.val_eq_imp
      show (IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)).val = (0#i64).val
      rw [hval, h]; rfl
  rw [key]
  constructor
  · intro h
    refine ⟨a.val.tdiv 2, ?_⟩
    have := Int.mul_tdiv_add_tmod a.val 2
    omega
  · rintro ⟨k, hk⟩
    have hdvd : (2:Int) ∣ a.val := ⟨k, hk⟩
    exact Int.tmod_eq_zero_of_dvd hdvd

/-- Bool parity predicate matching the body's test. -/
def parityBool (x : Std.I64) : Bool := decide (x.val % 2 = 0)

theorem parityBool_iff (x : Std.I64) : parityBool x = true ↔ (∃ k : Int, x.val = 2 * k) := by
  unfold parityBool
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact ⟨x.val / 2, by omega⟩
  · rintro ⟨k, hk⟩; omega

/-- Number of even entries in the suffix of `nums.val` starting at index `s`. -/
def numEvenFrom (nums : Slice Std.I64) (s : Nat) : Nat :=
  ((nums.val.drop s).filter (fun x : Std.I64 => parityBool x = true)).length

/-- Beyond the length, there are no even entries. -/
theorem numEvenFrom_eq_zero (nums : Slice Std.I64) (s : Nat) (hs : nums.val.length ≤ s) :
    numEvenFrom nums s = 0 := by
  unfold numEvenFrom
  rw [List.drop_eq_nil_of_le hs]
  simp

/-- Recurrence at the head of the suffix. -/
theorem numEvenFrom_succ (nums : Slice Std.I64) (s : Nat) (hs : s < nums.val.length) :
    numEvenFrom nums s
      = (if parityBool (nums.val[s]) = true then 1 else 0) + numEvenFrom nums (s + 1) := by
  unfold numEvenFrom
  rw [List.drop_eq_getElem_cons hs, List.filter_cons]
  rcases Bool.eq_false_or_eq_true (parityBool (nums.val[s])) with h | h <;>
    simp [h] <;> omega

/-- UScalar `i + 1` does not wrap when the value is small. -/
theorem usize_add_one (i : Std.Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, h⟩ := by
  show Aeneas.Std.UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
  split
  · rfl
  · exact absurd h (not_lt.mpr (by omega))

/-- Indexing the slice at an in-bounds Usize index recovers the underlying element. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]!) := by
  have key : nums.val[i.val]? = some nums.val[i.val] :=
    List.getElem?_eq_getElem h
  simp only [Slice.index_usize]
  split
  · rename_i heq
    rw [Slice.getElem?_Usize_eq nums i] at heq
    rw [key] at heq
    exact absurd heq (by simp)
  · rename_i x hx
    rw [Slice.getElem?_Usize_eq nums i] at hx
    rw [key] at hx
    rw [Option.some.injEq] at hx
    subst hx
    congr 1
    rw [LawfulGetElem.getElem!_def, key]

/-- Value of the body's parity test. -/
theorem mod_two_eq (a : Std.I64) :
    (a % (2#i64) : Result Std.I64)
      = ok (IScalar.mk (ty := IScalarTy.I64) (a.bv.srem (2#i64).bv)) := by
  unfold Aeneas.Std.instHModIScalarResult Aeneas.Std.IScalar.rem
  norm_num

/-- Adding one to an `I64` accumulator, in the Result monad, and recovering its value,
    provided the result stays in the valid range. -/
theorem add_one_result (ec : Std.I64) (hb : ec.val + 1 < 2 ^ 63) :
    ∃ ec' : Std.I64, (ec + 1#i64 : Result Std.I64) = ok ec' ∧ ec'.val = ec.val + 1 := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  set v : Int := ec.val + 1 with hv
  have hmin : -(9223372036854775808 : Int) ≤ ec.val := by
    have h := ec.bv.le_toInt (w := 64)
    simp only [show (64 : Nat) - 1 = 63 from rfl, show (2 : Int) ^ 63 = 9223372036854775808 from rfl] at h
    simpa using h
  have hmax : ec.val < 9223372036854775808 := by
    have h := ec.bv.toInt_lt (w := 64)
    simp only [show (64 : Nat) - 1 = 63 from rfl, show (2 : Int) ^ 63 = 9223372036854775808 from rfl] at h
    simpa using h
  have hcheck : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [hnb, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · show -(9223372036854775808 : Int) ≤ v; rw [hv]; omega
    · show v < 9223372036854775808; rw [hv]; omega
  refine ⟨IScalar.mk (ty := IScalarTy.I64) ((v : Int) : BitVec 64), ?_, ?_⟩
  · show Aeneas.Std.IScalar.add ec (1#i64) = _
    unfold Aeneas.Std.IScalar.add
    show Aeneas.Std.IScalar.tryMk IScalarTy.I64 v = _
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hcheck]
    rfl
  · show ((v : Int) : BitVec 64).toInt = ec.val + 1
    have hrange : -2 ^ (64 - 1) ≤ v ∧ v < 2 ^ (64 - 1) := by
      rw [hv]
      have e : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by norm_num
      rw [e]
      refine ⟨?_, ?_⟩
      · have := hmin; omega
      · have := hb; omega
    have key : ((v : Int) : BitVec 64).toInt = v := by
      have h := BitVec.toInt_ofInt_eq_self (w := 64) (by norm_num) hrange.1 hrange.2
      have heq : ((v : Int) : BitVec 64) = BitVec.ofInt 64 v := rfl
      rw [heq]; exact h
    rw [key, hv]

/-- One iteration of the loop body, when the index is in bounds. -/
theorem body_step (nums : Slice Std.I64) (ec : Std.I64) (i : Std.Usize)
    (hlt : i.val < nums.val.length)
    (hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i =
      (do
        let even_count1 ← if (IScalar.mk (ty := IScalarTy.I64)
              ((nums.val[i.val]! : Std.I64).bv.srem (2#i64).bv) = 0#i64)
            then (ec + 1#i64 : Result Std.I64) else ok ec
        ok (ControlFlow.cont (even_count1, (⟨i.val + 1, hwrap⟩ : Std.Usize))) :
        Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
  have hcond : i < Slice.len nums := hlt
  unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
  rw [if_pos hcond, index_usize_eq nums i hlt, usize_add_one i hwrap]
  simp only [bind_ok, mod_two_eq]

/-- The loop characterization: after starting at index `i` with accumulator `ec`,
    the loop returns `ec + (number of even entries in nums.val[i..])`. -/
theorem has_trailing_zeros_loop_eq (nums : Slice Std.I64)
    (hbig : nums.val.length < 2 ^ UScalarTy.Usize.numBits)
    (hlen63 : nums.val.length < 2 ^ 63) :
    ∀ (m : Nat) (ec : Std.I64) (i : Std.Usize),
      nums.val.length - i.val ≤ m →
      0 ≤ ec.val ∧ ec.val ≤ i.val → ec.val < 2 ^ 63 →
      ∃ V : Std.I64, Aegis.HasTrailingZeros.has_trailing_zeros_loop nums ec i = ok V ∧
        V.val = ec.val + numEvenFrom nums i.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ec i hmi hinv hsmall
    rw [Aegis.HasTrailingZeros.has_trailing_zeros_loop.eq_1, Aeneas.Std.loop.eq_1]
    dsimp only
    by_cases hlt : i.val < nums.val.length
    · -- in bounds: one iteration
      have hwrap : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        omega
      -- the recursion target value
      have hidx : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
      have hlen : nums.val.length - (⟨i.val + 1, hwrap⟩ : Std.Usize).val ≤ m - 1 := by
        rw [hidx]; omega
      -- the parity condition matches the body's condition
      have hparity : ((IScalar.mk (ty := IScalarTy.I64)
          ((nums.val[i.val]! : Std.I64).bv.srem (2#i64).bv) = 0#i64))
          = (parityBool (nums.val[i.val]) = true) := by
        have hge : (nums.val[i.val]! : Std.I64) = nums.val[i.val] :=
          getElem!_pos nums.val i.val hlt
        have h1 := parity_iff (nums.val[i.val])
        have h2 : ((nums.val[i.val] : Std.I64) % (2#i64) : Result Std.I64)
            = ok (0#i64) ↔
            (IScalar.mk (ty := IScalarTy.I64)
              ((nums.val[i.val] : Std.I64).bv.srem (2#i64).bv) = 0#i64) := by
          rw [mod_two_eq, Result.ok.injEq]
        rw [parityBool_iff, hge]
        exact propext (h2.symm.trans h1)
      -- recurse on both possible conditions
      by_cases hc : (IScalar.mk (ty := IScalarTy.I64)
          ((nums.val[i.val]! : Std.I64).bv.srem (2#i64).bv) = 0#i64)
      · -- condition true: even, increment counter
        have hb : ec.val + 1 < 2 ^ 63 := by
          have := hinv.2; omega
        obtain ⟨ec', hstep_eq, hval'⟩ := add_one_result ec hb
        have hidx : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        rw [body_step nums ec i hlt hwrap, hstep_eq]
        simp only [hc, if_true, bind_ok]
        obtain ⟨V, hVeq, hVval⟩ := ih (m - 1) (by omega)
          ec' ⟨i.val + 1, hwrap⟩ hlen
          ⟨by omega, by rw [hidx]; omega⟩ (by omega)
        refine ⟨V, hVeq, ?_⟩
        have hpb : parityBool (nums.val[i.val]) = true := hparity ▸ hc
        have hidx : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        have hstep := numEvenFrom_succ nums i.val hlt
        rw [hVval, hidx, hstep]
        simp only [hpb, if_true]
        rw [hval']; omega
      · -- condition false: odd, keep counter
        have hidx : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        rw [body_step nums ec i hlt hwrap]
        simp only [hc, if_false, bind_ok]
        obtain ⟨V, hVeq, hVval⟩ := ih (m - 1) (by omega)
          ec ⟨i.val + 1, hwrap⟩ hlen
          ⟨hinv.1, by rw [hidx]; omega⟩ hsmall
        refine ⟨V, hVeq, ?_⟩
        have hpb : parityBool (nums.val[i.val]) = false := by
          rcases Bool.eq_false_or_eq_true (parityBool (nums.val[i.val])) with h | h
          · have hnot : ¬ (parityBool (nums.val[i.val]) = true) := hparity ▸ hc
            exact absurd h hnot
          · exact h
        have hidx : (⟨i.val + 1, hwrap⟩ : Std.Usize).val = i.val + 1 := rfl
        have hstep := numEvenFrom_succ nums i.val hlt
        rw [hVval, hidx, hstep]
        have hzero : (if parityBool (nums.val[i.val]) = true then (1:Nat) else 0) = 0 := by
          rw [if_neg (by rw [hpb]; decide)]
        rw [hzero]; omega
    · -- out of bounds: terminate
      have hcond : ¬ (i < Slice.len nums) := hlt
      have hdone : Aegis.HasTrailingZeros.has_trailing_zeros_loop.body nums ec i
          = ok (ControlFlow.done ec) := by
        unfold Aegis.HasTrailingZeros.has_trailing_zeros_loop.body
        simp only [if_neg hcond]
      rw [hdone]
      refine ⟨ec, ?_, ?_⟩
      · simp only [bind_ok]
      · have hzero : numEvenFrom nums i.val = 0 := numEvenFrom_eq_zero nums i.val (by omega)
        rw [hzero]; show ec.val = ec.val + 0; omega

/-- `toInt` and `toNat` have the same parity for a 64-bit bitvector. -/
theorem toInt_mod_two (x : BitVec 64) : x.toInt % 2 = (x.toNat : Int) % 2 := by
  rw [BitVec.toInt_eq_msb_cond]; split <;> · rename_i h; omega

/-- An integer is even iff the 0-th bit of its 64-bit representation is low. -/
theorem evenInt_iff_getLsbD (a : Int) :
    (∃ k : Int, a = 2 * k) ↔ (BitVec.ofInt 64 a).getLsbD 0 = false := by
  have hmod : (∃ k : Int, a = 2 * k) ↔ a % 2 = 0 := by
    constructor
    · rintro ⟨k, rfl⟩; omega
    · rintro h; exact ⟨a / 2, by omega⟩
  rw [hmod]
  have htn : (BitVec.ofInt 64 a).toNat = (a % (2:ℤ)^64).toNat := by
    rw [BitVec.toNat_ofInt]; norm_num
  have hgl : (BitVec.ofInt 64 a).getLsbD 0 = (BitVec.ofInt 64 a).toNat.testBit 0 := by
    unfold BitVec.getLsbD; rfl
  have hpos : (0:ℤ) ≤ a % 2^64 := Int.emod_nonneg a (by positivity)
  have hcast : ((a % 2^64).toNat : Int) = a % 2^64 := Int.toNat_of_nonneg hpos
  rw [hgl, htn, Nat.testBit_zero]
  have key : ((a % 2^64).toNat : Int) % 2 = a % 2 := by
    rw [hcast]
    have h2 : (2:ℤ) ∣ 2^64 := ⟨2^63, by ring⟩
    omega
  have h3 : (((a % 2^64).toNat : Int) % 2).toNat = (a % 2).toNat := by rw [key]
  rw [decide_eq_false_iff_not]; omega

/-- The number of even indices in `range l.length` equals the number of even entries of `l`. -/
theorem filter_range_length_eq (l : List Std.I64) (P : Std.I64 → Bool) :
    ((List.range l.length).filter (fun k => P (l[k]!))).length
      = (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hlen : (a :: t).length = t.length + 1 := rfl
    -- range (len+1) = 0 :: map succ (range len)
    have hrange : List.range (t.length + 1) = 0 :: List.map Nat.succ (List.range t.length) := by
      rw [List.range_succ_eq_map]
    -- the head element: (a::t)[0]! = a
    have hhead : (a :: t)[0]! = a := List.getElem!_cons_zero
    -- the mapped indices: (a::t)[succ i]! = t[i]!
    have hpred_map : ∀ i, P ((a :: t)[Nat.succ i]!) = P (t[i]!) := by
      intro i
      rw [List.getElem!_cons_succ]
    -- rewrite the filter on range
    have hsplit : ((List.range (a :: t).length).filter (fun k => P ((a :: t)[k]!)))
        = (if P a then [0] else [])
          ++ (List.map Nat.succ (List.range t.length)).filter (fun k => P ((a :: t)[k]!)) := by
      rw [hlen, hrange, List.filter_cons, hhead]
      by_cases hpa : P a <;> simp [hpa, List.cons_append]
    -- the filtered map has the same length as the range filter on t
    have hmaplen : ((List.map Nat.succ (List.range t.length)).filter (fun k => P ((a :: t)[k]!))).length
        = ((List.range t.length).filter (fun k => P (t[k]!))).length := by
      rw [List.filter_map, List.length_map]
      congr 1
    rw [hsplit, List.length_append, hmaplen, ih]
    -- RHS: filter on (a::t)
    have hrhs : ((a :: t).filter P).length = (t.filter P).length + (if P a then 1 else 0) := by
      rw [List.filter_cons]
      by_cases hpa : P a <;> simp [hpa]
    rw [hrhs]
    by_cases hpa : P a <;> simp [hpa] <;> omega

end Aegis.SpecHelpers

end -- Aegis.HasTrailingZeros.SpecHelpers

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

 /-- `bor a b` is even iff both `a` and `b` are even. -/
theorem evenInt_bor (a b : Int) :
    EvenInt (bor a b) ↔ EvenInt a ∧ EvenInt b := by
  unfold EvenInt bor
  have hchain : (((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt) % 2 = 0
      ↔ ((BitVec.ofInt 64 a).getLsbD 0 = false) ∧ ((BitVec.ofInt 64 b).getLsbD 0 = false) := by
    have h1 : (((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt) % 2 = 0
        ↔ ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toNat % 2 = 0 := by
      have := Aegis.SpecHelpers.toInt_mod_two ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)); omega
    have hgl : ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).getLsbD 0
        = ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toNat.testBit 0 := by
      unfold BitVec.getLsbD; rfl
    have hna : ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toNat % 2 = 0
        ↔ ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).getLsbD 0 = false := by
      rw [hgl, Nat.testBit_zero, decide_eq_false_iff_not]
      constructor
      · intro h hc; omega
      · intro h; omega
    have hor : ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).getLsbD 0
        = ((BitVec.ofInt 64 a).getLsbD 0 || (BitVec.ofInt 64 b).getLsbD 0) :=
      BitVec.getLsbD_or
    calc (((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt) % 2 = 0
        ↔ ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toNat % 2 = 0 := h1
      _ ↔ ((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).getLsbD 0 = false := hna
      _ ↔ ((BitVec.ofInt 64 a).getLsbD 0 = false) ∧ ((BitVec.ofInt 64 b).getLsbD 0 = false) := by
          rw [hor]; cases (BitVec.ofInt 64 a).getLsbD 0 <;> cases (BitVec.ofInt 64 b).getLsbD 0 <;> simp
  have ea := Aegis.SpecHelpers.evenInt_iff_getLsbD a
  have eb := Aegis.SpecHelpers.evenInt_iff_getLsbD b
  constructor
  · intro h
    have hmod : (((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt) % 2 = 0 := by
      obtain ⟨k, hk⟩ := h; omega
    rw [hchain] at hmod
    exact ⟨ea.mpr hmod.1, eb.mpr hmod.2⟩
  · rintro ⟨ha, hb⟩
    have hmod : (((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt) % 2 = 0 := by
      rw [hchain]; exact ⟨ea.mp ha, eb.mp hb⟩
    refine ⟨((BitVec.ofInt 64 a) ||| (BitVec.ofInt 64 b)).toInt / 2, ?_⟩
    omega

/-- `orOver f S` is even iff every element of `S` maps to an even value under `f`. -/
theorem evenInt_orOver (f : Nat → Int) (S : List Nat) :
    EvenInt (orOver f S) ↔ ∀ k ∈ S, EvenInt (f k) := by
  induction S with
  | nil =>
    simp only [orOver]
    constructor
    · intro _ k hk; simp at hk
    · intro _; exact ⟨0, by simp⟩
  | cons hd tl ih =>
    simp only [orOver, List.mem_cons]
    rw [evenInt_bor, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases hk with rfl | hk
      · exact h1
      · exact h2 k hk
    · intro h; exact ⟨h hd (Or.inl rfl), fun k hk => h k (Or.inr hk)⟩

/-- For an in-bounds index, `EvenInt (item nums k)` holds iff the entry's parity bit is low. -/
theorem item_even_iff_parityBool (nums : Slice Std.I64) (k : Nat) (hk : k < nums.val.length) :
    EvenInt (item nums k) ↔ Aegis.SpecHelpers.parityBool (nums.val[k]!) = true := by
  unfold EvenInt
  have hitem : item nums k = (nums.val[k]!).val := by
    unfold item
    rw [getElem!_pos nums.val k hk, List.getElem?_eq_getElem hk]
  rw [hitem, Aegis.SpecHelpers.parityBool_iff]

  /-- The function returns a result r, and r = true if and only if there exists a set S of indices such that S is a subset of {0, 1, ..., len(nums)-1}, |S| >= 2, and the bitwise OR of nums[k] over all k in S is even (equivalently, has at least one trailing zero in binary).
    Preconditions: nums is a slice of 64-bit signed integers with 2 <= len(nums) <= 100, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 2 ≤ nums.val.length) (hlen' : nums.val.length ≤ 100)
      (hrange : ∀ i, i < nums.val.length → 1 ≤ item nums i ∧ item nums i ≤ 100) :
      ∃ r, Aegis.HasTrailingZeros.has_trailing_zeros nums = ok r ∧
        (r = true ↔ ∃ S : List Nat, (∀ k ∈ S, k < nums.val.length) ∧ S.Nodup ∧
          2 ≤ S.length ∧ EvenInt (orOver (item nums) S)) := by
    have hnumbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hbig : nums.val.length < 2 ^ UScalarTy.Usize.numBits := by
      have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
        rw [hnumbits]; exact System.Platform.le_numBits
      have : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
      have hle100 : nums.val.length ≤ 100 := hlen'
      have : (100:ℕ) < 2 ^ 32 := by norm_num
      omega
    have hlen63 : nums.val.length < 2 ^ 63 := by
      have : (100:ℕ) < 2 ^ 63 := by norm_num
      omega
    obtain ⟨V, hVeq, hVval⟩ :=
      Aegis.SpecHelpers.has_trailing_zeros_loop_eq nums hbig hlen63
        nums.val.length (0#i64) (0#usize) (by simp) ⟨by simp, by simp⟩ (by norm_num)
    -- the list of even indices
    set E : List Nat :=
      (List.range nums.val.length).filter
        (fun k => Aegis.SpecHelpers.parityBool (nums.val[k]!) = true) with hE
    -- the length of E equals numEvenFrom
    have hElen : E.length = Aegis.SpecHelpers.numEvenFrom nums 0 := by
      have h := Aegis.SpecHelpers.filter_range_length_eq nums.val
        (fun x : Std.I64 => Aegis.SpecHelpers.parityBool x)
      show ((List.range nums.val.length).filter
        (fun k => Aegis.SpecHelpers.parityBool (nums.val[k]!) = true)).length
          = Aegis.SpecHelpers.numEvenFrom nums 0
      unfold Aegis.SpecHelpers.numEvenFrom
      rw [List.drop_zero]
      exact h
    refine ⟨decide (2 ≤ V.val), ?_, ?_⟩
    · -- the function returns the right result
      unfold Aegis.HasTrailingZeros.has_trailing_zeros
      rw [hVeq]
      simp only [bind_ok]
      congr 1
    · -- the iff
      have hVval' : V.val = Aegis.SpecHelpers.numEvenFrom nums 0 := by rw [hVval]; simp
      simp only [decide_eq_true_eq]
      rw [hVval']
      constructor
      · -- forward: 2 ≤ numEvenFrom → ∃ S
        intro hge
        refine ⟨E.take 2, ?_, ?_, ?_, ?_⟩
        · -- bounds
          intro k hk
          have hkE : k ∈ E := List.mem_of_mem_take hk
          rw [hE, List.mem_filter, List.mem_range] at hkE
          exact hkE.1
        · -- nodup
          have hEnd : List.Nodup E := by
            rw [hE]; exact (List.nodup_range).filter _
          exact (List.take_sublist 2 E).nodup hEnd
        · -- length ≥ 2
          have hlt : (E.take 2).length = min 2 E.length := List.length_take
          rw [hlt]
          omega
        · -- even
          rw [evenInt_orOver]
          intro k hk
          have hkE : k ∈ E := List.mem_of_mem_take hk
          rw [hE, List.mem_filter] at hkE
          have hk := List.mem_range.mp hkE.1
          have hpb := hkE.2
          simpa only [decide_eq_true_eq] using
            (item_even_iff_parityBool nums k hk).mpr hpb
      · -- backward: ∃ S → 2 ≤ numEvenFrom
        rintro ⟨S, hbdd, hnodup, hlen, heven⟩
        -- every index in S is even, so S embeds into E
        have hsub : ∀ k ∈ S, k ∈ E := by
          intro k hk
          rw [hE, List.mem_filter, List.mem_range]
          refine ⟨hbdd k hk, ?_⟩
          have hevenK : EvenInt (item nums k) :=
            (evenInt_orOver (item nums) S).mp heven k hk
          exact (item_even_iff_parityBool nums k (hbdd k hk)).mp hevenK
        have hcard : S.length ≤ E.length :=
          List.Nodup.length_le_of_subset hnodup hsub
        omega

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
