import Aegis.HasTrailingZeros.Code.Funs

/-
Proof of `spec_10` (check-if-bitwise-or-has-trailing-zeros).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasTrailingZeros.Code.Helpers

/-!
Semantic characterization of `has_trailing_zeros_loop`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.HasTrailingZeros

namespace Dev.HasTrailingZeros

/-- Number of even entries (by value parity) in the list `l`. -/
def evenCount (l : List Std.I64) : Nat := l.countP (fun a => a.val % 2 = 0)

/-- Number of even entries in `nums.val` from index `i` to the end. -/
def evenFrom (nums : Slice Std.I64) (i : Nat) : Nat :=
  evenCount (nums.val.drop i)

/-- One unfolding step of the loop. -/
theorem has_trailing_zeros_loop_step (nums : Slice Std.I64) (c : Std.I64) (i : Std.Usize) :
    has_trailing_zeros_loop nums c i
      = (has_trailing_zeros_loop.body nums c i) >>= fun r =>
          match r with
          | ControlFlow.cont x => has_trailing_zeros_loop nums x.1 x.2
          | ControlFlow.done x => ok x := by
  conv_lhs => rw [has_trailing_zeros_loop.eq_1]
  unfold Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- `evenCount` on a cons. -/
theorem evenCount_cons (a : Std.I64) (t : List Std.I64) :
    evenCount (a :: t) = (if a.val % 2 = 0 then 1 else 0) + evenCount t := by
  simp only [evenCount, List.countP_cons]
  by_cases hc : a.val % 2 = 0 <;> simp [hc] <;> omega

/-- Recurrence for `evenFrom` within the bounds of the slice. -/
theorem evenFrom_succ (nums : Slice Std.I64) (i : Nat) (h : i < nums.val.length) :
    evenFrom nums i = (if nums.val[i].val % 2 = 0 then 1 else 0) + evenFrom nums (i + 1) := by
  simp only [evenFrom]
  rw [List.drop_eq_getElem_cons h]
  rw [evenCount_cons]

/-- Value of `index_usize` for an in-bounds index. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (h : (i : Nat) < nums.val.length) :
    Aeneas.Std.Slice.index_usize nums i = ok (nums.val[(i : Nat)]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show nums[i]? = nums.val[(i : Nat)]? from rfl, List.getElem?_eq_getElem h]

/-- Injectivity of `ok`. -/
theorem ok_inj {α : Type u} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by
  unfold Aeneas.Std.Result at h
  have h2 := Data.Coinductive.ITree.fold_injective h
  injection h2

/-- Mod bridge: for valid I64, `a % 2` returns `ok (ofInt (a.val % 2))`. -/
theorem mod_two_bridge (a : Std.I64) (h1 : 1 ≤ a.val) (h2 : a.val ≤ 100) :
    (a % (2#i64) : Result Std.I64) = ok (Std.I64.ofInt (a.val % 2 : ℤ)
      ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
        by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩) := by
  unfold HMod.hMod instHModIScalarResult IScalar.rem
  dsimp only
  rw [if_pos (by decide)]
  congr 1
  apply IScalar.val_eq_imp
  show (a.bv.srem (2#i64).bv).toInt = _
  rw [BitVec.toInt_srem]
  have e1 : a.bv.toInt = a.val := rfl
  have e2 : (2#i64).bv.toInt = (2:ℤ) := rfl
  rw [e1, e2, IScalar.ofInt_val_eq]
  exact Int.tmod_eq_emod_of_nonneg (by omega)

/-- Add bridge: when the sum is in range, `a + b = ok (a + b)`. -/
theorem add_bridge (a b : Std.I64) (ha0 : 0 ≤ a.val) (hb0 : 0 ≤ b.val)
    (hb : a.val + b.val ≤ (9223372036854775807:ℤ)) :
    (a + b : Result Std.I64) = ok (Std.I64.ofInt (a.val + b.val)
      ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
        by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩) := by
  have hbounds : IScalar.check_bounds IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb] at *
    simp only [decide_eq_true_eq]
    constructor <;> omega
  show (ofOption (IScalar.tryMkOpt IScalarTy.I64 (a.val + b.val)) integerOverflow) = _
  unfold IScalar.tryMkOpt
  rw [dif_pos hbounds]
  rfl

/-- The loop body condition `i3 = 0` is equivalent to parity of the value. -/
theorem body_cond_iff (a : Std.I64) (h1 : 1 ≤ a.val) (h2 : a.val ≤ 100) :
    ((a % (2#i64) : Result Std.I64) = ok (0#i64)) ↔ (a.val % 2 = 0) := by
  have hmod := mod_two_bridge a h1 h2
  rw [hmod]
  constructor
  · intro h
    have hval : (Std.I64.ofInt (a.val % 2 : ℤ) _ : Std.I64) = (0#i64 : Std.I64) := ok_inj h
    have := congrArg IScalar.val hval
    simp only [IScalar.ofInt_val_eq] at this
    have h0 : (0#i64).val = 0 := rfl
    omega
  · intro h
    congr 1
    apply IScalar.val_eq_imp
    show (Std.I64.ofInt (a.val % 2 : ℤ) _).val = (0#i64).val
    rw [IScalar.ofInt_val_eq]
    have h0 : (0#i64).val = 0 := rfl
    omega

/-- Usize successor bridge: `i + 1 = ok (i.val + 1)` when the value is in range. -/
theorem usize_succ_bridge (i : Std.Usize) (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + (1#usize) : Result Std.Usize) = ok (⟨i.val + 1, hi⟩) := by
  unfold HAdd.hAdd instHAddUScalarResult UScalar.add UScalar.tryMk
  show ofOption (UScalar.tryMkOpt UScalarTy.Usize (i.val + 1)) integerOverflow = _
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact hi
  unfold UScalar.tryMkOpt
  rw [dif_pos hb]
  rfl

/-- `99 < 2 ^ numBits` for the Usize type, on any supported platform. -/
theorem small_lt_two_pow_numBits : (100 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num

/-- Body reduction for an in-bounds index: reduce the first two binds
(index_usize and the parity test), leaving the remaining bind chain. -/
theorem body_eq (nums : Slice Std.I64) (c : Std.I64) (i : Std.Usize)
    (h : i < Aeneas.Std.Slice.len nums) (hin : (i : Nat) < nums.val.length)
    (hrange1 : 1 ≤ (nums.val[(i : Nat)]).val) (hrange2 : (nums.val[(i : Nat)]).val ≤ 100) :
    has_trailing_zeros_loop.body nums c i
      = ((if (Std.I64.ofInt ((nums.val[(i : Nat)]).val % 2 : ℤ)
            ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
              by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩)
              = (0#i64 : Std.I64)
            then c + (1#i64) else ok c) >>= fun even_count1 =>
              (i + (1#usize)) >>= fun i4 =>
                ok (ControlFlow.cont (even_count1, i4))) := by
  -- reduce the body to its nested-bind form
  have hbody : has_trailing_zeros_loop.body nums c i
      = (ok (nums.val[(i : Nat)]) : Result Std.I64) >>= fun i2 =>
          (i2 % (2#i64)) >>= fun i3 =>
            (if i3 = (0#i64) then c + (1#i64) else ok c) >>= fun even_count1 =>
              (i + (1#usize)) >>= fun i4 =>
                ok (ControlFlow.cont (even_count1, i4)) := by
    unfold has_trailing_zeros_loop.body
    rw [if_pos h]
    rw [show (Aeneas.Std.Slice.index_usize nums i : Result Std.I64)
          = ok (nums.val[(i : Nat)]) from index_usize_eq nums i hin]
    rfl
  rw [hbody]
  rw [bind_tc_ok]
  rw [show ((nums.val[(i : Nat)]) % (2#i64) : Result Std.I64)
        = ok (Std.I64.ofInt ((nums.val[(i : Nat)]).val % 2 : ℤ)
            ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
              by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩)
        from mod_two_bridge _ hrange1 hrange2]
  rw [bind_tc_ok]

/-- `(Slice.len nums).val = nums.val.length`. -/
theorem slice_len_val (nums : Slice Std.I64) :
    (Aeneas.Std.Slice.len nums).val = nums.val.length := rfl

/-- When the index is past the end, `evenFrom` is zero. -/
theorem evenFrom_at_len (nums : Slice Std.I64) :
    evenFrom nums nums.val.length = 0 := by
  simp only [evenFrom]
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

/-- `evenFrom` never exceeds the length of the list. -/
theorem evenFrom_le (nums : Slice Std.I64) (i : Nat) :
    evenFrom nums i ≤ nums.val.length := by
  unfold evenFrom evenCount
  have h1 : (nums.val.drop i).countP (fun a => a.val % 2 = 0) ≤ (nums.val.drop i).length :=
    List.countP_le_length
  have h2 : (nums.val.drop i).length ≤ nums.val.length := by
    rw [List.length_drop]; omega
  omega

/-- The I64 value with underlying natural number `n`, given a range bound. -/
def ofIntSmall (n : Nat) (h : n ≤ 9223372036854775807) : Std.I64 :=
  Std.I64.ofInt (n : ℤ)
    ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
      by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩

@[simp] theorem ofIntSmall_val (n : Nat) (h : n ≤ 9223372036854775807) :
    (ofIntSmall n h).val = n := by
  unfold ofIntSmall
  rw [IScalar.ofInt_val_eq]

/-- The I64 value reached by the loop: starting from `c`, add one for each even
entry in the suffix starting at index `i`. Its underlying number is `c.val + evenFrom`. -/
def loopVal (c : Std.I64) (k : Nat) (hcnonneg : 0 ≤ c.val)
    (h : c.val + (k : ℤ) ≤ (9223372036854775807 : ℤ)) : Std.I64 :=
  Std.I64.ofInt (c.val + (k : ℤ))
    ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
      by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩

@[simp] theorem loopVal_val (c : Std.I64) (k : Nat) (hcnonneg : 0 ≤ c.val)
    (h : c.val + (k : ℤ) ≤ (9223372036854775807 : ℤ)) :
    (loopVal c k hcnonneg h).val = c.val + (k : ℤ) := by
  unfold loopVal
  rw [IScalar.ofInt_val_eq]

/-- Characterization of the loop: after `fuel` steps from index `i`
(with `i.val + fuel = len`), the count of even values is `evenFrom nums i.val`. -/
theorem loop_eq (nums : Slice Std.I64) (hlen : nums.val.length ≤ 100)
    (hrange : ∀ k (h : k < nums.val.length),
      1 ≤ (nums.val[k]'h).val ∧ (nums.val[k]'h).val ≤ 100) :
    ∀ (c : Std.I64) (fuel : Nat) (i : Std.Usize) (hcnonneg : 0 ≤ c.val)
      (hsum : i.val + fuel = nums.val.length)
      (hinv : c.val + (evenFrom nums i.val : ℤ) ≤ (nums.val.length : ℤ)),
      ∃ h : c.val + (evenFrom nums i.val : ℤ) ≤ (9223372036854775807 : ℤ),
        has_trailing_zeros_loop nums c i = ok (loopVal c (evenFrom nums i.val) hcnonneg h) := by
  intro c fuel
  revert c
  induction fuel with
  | zero =>
    intro c i hcnonneg hsum hinv
    have hi : i.val = nums.val.length := by omega
    have hbody : has_trailing_zeros_loop.body nums c i
        = ok (ControlFlow.done c) := by
      unfold has_trailing_zeros_loop.body
      rw [if_neg (by
        intro hlt
        have : (i.val : Nat) < nums.val.length := hlt
        omega)]
    rw [has_trailing_zeros_loop_step, hbody]
    simp only [bind_tc_ok]
    have heven : evenFrom nums i.val = 0 := by rw [hi]; exact evenFrom_at_len nums
    refine ⟨by rw [heven]; push_cast; omega, ?_⟩
    congr 1
    apply IScalar.val_eq_imp
    rw [loopVal_val, heven]
    norm_num
  | succ fuel ih =>
    intro c i hcnonneg hsum hinv
    have hilt : i.val < nums.val.length := by omega
    have hlt : i < Aeneas.Std.Slice.len nums := by
      show i.val < (Aeneas.Std.Slice.len nums).val
      rw [slice_len_val]; exact hilt
    have hin : (i : Nat) < nums.val.length := hilt
    -- bounds on the current entry
    have hrange1 : 1 ≤ (nums.val[(i : Nat)]'hin).val := (hrange (i : Nat) hin).1
    have hrange2 : (nums.val[(i : Nat)]'hin).val ≤ 100 := (hrange (i : Nat) hin).2
    -- the successor index, as a Usize with value i.val + 1
    have hsucc_bound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hlt2 : i.val < nums.val.length := hilt
      have := small_lt_two_pow_numBits
      omega
    set jsucc : Std.Usize := ⟨i.val + 1, hsucc_bound⟩ with hjsucc
    have hjsucc_val : jsucc.val = i.val + 1 := rfl
    rw [has_trailing_zeros_loop_step]
    rw [body_eq nums c i hlt hin hrange1 hrange2]
    -- the bridge for the successor index
    have hbridge : (i + (1#usize) : Result Std.Usize) = ok jsucc :=
      usize_succ_bridge i hsucc_bound
    -- the fuel relation for the inductive step at the successor index
    have hsum' : jsucc.val + fuel = nums.val.length := by rw [hjsucc_val]; omega
    -- the parity condition in the body matches actual parity
    have hcond : ((Std.I64.ofInt ((nums.val[(i : Nat)]).val % 2 : ℤ)
            ⟨by have : IScalar.cMin IScalarTy.I64 = (-9223372036854775808:ℤ) := rfl; omega,
              by have : IScalar.cMax IScalarTy.I64 = (9223372036854775807:ℤ) := rfl; omega⟩)
            = (0#i64 : Std.I64)) ↔ (nums.val[(i : Nat)]).val % 2 = 0 := by
      constructor
      · intro h
        have hval := congrArg IScalar.val h
        rw [IScalar.ofInt_val_eq] at hval
        have h0 : (0#i64).val = 0 := rfl
        omega
      · intro h
        apply IScalar.val_eq_imp
        rw [IScalar.ofInt_val_eq]
        have h0 : (0#i64).val = 0 := rfl
        omega
    -- bounds on the added count value
    by_cases hpar : (nums.val[(i : Nat)]).val % 2 = 0
    · -- even: count increments by one
      rw [if_pos (hcond.mpr hpar)]
      -- reduce the first bind: c + 1 = ok (loopVal c 1)
      have hadd : (c + (1#i64) : Result Std.I64) = ok (loopVal c 1 hcnonneg (by
            have h1 : (1#i64).val = 1 := rfl
            omega)) := by
        have hb := add_bridge c (1#i64) hcnonneg (by decide) (by
          have : (1#i64).val = 1 := rfl; omega)
        rw [hb]
        congr 1
      rw [hadd, bind_tc_ok, hbridge, bind_tc_ok]
      simp only [bind_tc_ok]
      -- now goal: ∃ h, loop nums (loopVal c 1) jsucc = ok (loopVal c (evenFrom i))
      have hc1nn : (0 : ℤ) ≤ (loopVal c 1 hcnonneg (by
            have h1 : (1#i64).val = 1 := rfl; omega)).val := by
        rw [loopVal_val]; omega
      have hc1val : (loopVal c 1 hcnonneg (by
            have h1 : (1#i64).val = 1 := rfl; omega)).val = c.val + 1 := by
        rw [loopVal_val]; norm_num
      -- invariant preserved at the successor for the even case
      have hinv_even : (loopVal c 1 hcnonneg (by
            have h1 : (1#i64).val = 1 := rfl; omega)).val
          + (evenFrom nums jsucc.val : ℤ) ≤ (nums.val.length : ℤ) := by
        rw [hc1val]
        have hdelta : evenFrom nums i.val = 1 + evenFrom nums (i.val + 1) := by
          rw [evenFrom_succ nums i.val hilt]; simp only [if_pos hpar]
        have hje : evenFrom nums jsucc.val = evenFrom nums (i.val + 1) := by rw [hjsucc_val]
        rw [hje]; rw [hdelta] at hinv; omega
      obtain ⟨_, hih⟩ := ih (loopVal c 1 hcnonneg (by
            have h1 : (1#i64).val = 1 := rfl; omega)) jsucc hc1nn hsum' hinv_even
      refine ⟨by omega, ?_⟩
      rw [hih]
      congr 1
      apply IScalar.val_eq_imp
      have hdelta : evenFrom nums i.val = 1 + evenFrom nums (i.val + 1) := by
        rw [evenFrom_succ nums i.val hilt]; simp only [if_pos hpar]
      have hje : evenFrom nums jsucc.val = evenFrom nums (i.val + 1) := by rw [hjsucc_val]
      simp only [loopVal_val, hc1val, hje, hdelta]
      omega
    · -- odd: count unchanged
      rw [if_neg (fun h => hpar (hcond.mp h))]
      rw [bind_tc_ok, hbridge]
      simp only [bind_tc_ok]
      -- goal: ∃ h, loop nums (ok c) jsucc = ok (loopVal c (evenFrom i))
      have hinv_odd : c.val + (evenFrom nums jsucc.val : ℤ) ≤ (nums.val.length : ℤ) := by
        have hdelta : evenFrom nums i.val = 0 + evenFrom nums (i.val + 1) := by
          rw [evenFrom_succ nums i.val hilt]; simp only [if_neg hpar]
        have hje : evenFrom nums jsucc.val = evenFrom nums (i.val + 1) := by rw [hjsucc_val]
        rw [hje]; rw [hdelta] at hinv; omega
      obtain ⟨_, hih⟩ := ih c jsucc hcnonneg hsum' hinv_odd
      refine ⟨by omega, ?_⟩
      rw [hih]
      congr 1
      apply IScalar.val_eq_imp
      have hdelta : evenFrom nums i.val = 0 + evenFrom nums (i.val + 1) := by
        rw [evenFrom_succ nums i.val hilt]; simp only [if_neg hpar]
      have hje : evenFrom nums jsucc.val = evenFrom nums (i.val + 1) := by rw [hjsucc_val]
      simp only [loopVal_val, hdelta, hje]
      omega

/-- `evenFrom nums 0` counts all even entries of `nums.val`. -/
theorem evenFrom_zero (nums : Slice Std.I64) :
    evenFrom nums 0 = evenCount nums.val := by
  simp only [evenFrom]
  rw [List.drop_zero]

/-- Characterization of `has_trailing_zeros`: the result is determined by
`evenFrom nums 0`. -/
theorem has_trailing_zeros_eq (nums : Slice Std.I64) (hlen : nums.val.length ≤ 100)
    (hrange : ∀ k (h : k < nums.val.length),
      1 ≤ (nums.val[k]'h).val ∧ (nums.val[k]'h).val ≤ 100) :
    ∀ (r : Bool), has_trailing_zeros nums = ok r →
      (evenFrom nums 0 ≥ 2 ↔ r = true) := by
  intro r hr
  -- instantiate loop_eq at c = 0, fuel = length, i = 0
  have hzero : (0#usize : Std.Usize).val = 0 := rfl
  have hsum : (0#usize : Std.Usize).val + nums.val.length = nums.val.length := by
    rw [hzero, Nat.zero_add]
  have hinv : (0#i64 : Std.I64).val + (evenFrom nums (0#usize : Std.Usize).val : ℤ)
      ≤ (nums.val.length : ℤ) := by
    rw [hzero]
    show (0#i64).val + (evenFrom nums 0 : ℤ) ≤ _
    have := evenFrom_le nums 0
    have h0 : (0#i64).val = 0 := rfl
    rw [h0]; push_cast; omega
  obtain ⟨hw, heq⟩ := loop_eq nums hlen hrange 0#i64 nums.val.length 0#usize
    (by show (0:ℤ) ≤ (0#i64).val; rfl) hsum hinv
  -- has_trailing_zeros unfolds to the loop then compares with 2
  -- the canonical result of `has_trailing_zeros`
  have hres : has_trailing_zeros nums = ok (decide (evenFrom nums 0 ≥ 2)) := by
    unfold has_trailing_zeros
    show (has_trailing_zeros_loop nums 0#i64 0#usize >>= fun ec => ok (decide (ec ≥ 2#i64)))
        = ok (decide (evenFrom nums 0 ≥ 2))
    rw [heq]
    simp only [bind_tc_ok]
    congr 1
    show decide ((loopVal (0#i64) (evenFrom nums (0#usize : Std.Usize).val)
          (by show (0:ℤ) ≤ (0#i64).val; rfl) hw).val ≥ (2#i64).val)
        = decide (evenFrom nums 0 ≥ 2)
    have hv : ((loopVal (0#i64) (evenFrom nums (0#usize : Std.Usize).val)
          (by show (0:ℤ) ≤ (0#i64).val; rfl) hw)).val = evenFrom nums 0 := by
      rw [loopVal_val]; show (0#i64).val + ((evenFrom nums (0#usize : Std.Usize).val : ℤ)) = _
      rw [show (0#i64).val = 0 from rfl, hzero]; push_cast; ring
    rw [hv]
    norm_num
  rw [hres] at hr
  have hinj : (decide (evenFrom nums 0 ≥ 2)) = r := ok_inj hr
  rw [← hinj]
  exact (eq_iff_iff.mp decide_eq_true_eq).symm

/-- `evenCount` is monotone under appending a single element. -/
theorem evenCount_le_append_singleton (l : List Std.I64) (a : Std.I64) :
    evenCount l ≤ evenCount (l ++ [a]) := by
  simp only [evenCount, List.countP_append]
  omega

/-- Monotonicity of `evenFrom nums 0` under appending a single element. -/
theorem evenFrom_zero_le_append (nums : Slice Std.I64) (x : Std.I64)
    (nums_appended : Slice Std.I64) (happ : nums_appended.val = nums.val ++ [x]) :
    evenFrom nums 0 ≤ evenFrom nums_appended 0 := by
  rw [evenFrom_zero, evenFrom_zero, happ]
  exact evenCount_le_append_singleton nums.val x

end Dev.HasTrailingZeros

end -- Aegis.HasTrailingZeros.Code.Helpers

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
    intro r_appended hnums happended
    -- convert hrange into the `[k]'h` form required by the semantic lemma
    have hrange' : ∀ k (h : k < nums.val.length),
        1 ≤ (nums.val[k]'h).val ∧ (nums.val[k]'h).val ≤ 100 := by
      intro k h
      have := hrange k h
      simp only [item] at this
      rw [List.getElem?_eq_getElem h] at this
      simpa using this
    -- length bound on the appended slice
    have hlen'app : nums_appended.val.length ≤ 100 := by
      rw [happ]; simp only [List.length_append, List.length_singleton]; omega
    -- the semantic characterization applied to both slices
    have hiff1 := Dev.HasTrailingZeros.has_trailing_zeros_eq nums (by omega : nums.val.length ≤ 100) hrange' true hnums
    have hrange'app : ∀ k (h : k < nums_appended.val.length),
        1 ≤ (nums_appended.val[k]'h).val ∧ (nums_appended.val[k]'h).val ≤ 100 := by
      intro k h
      by_cases hk : k < nums.val.length
      · have hval : nums_appended.val[k]'h = nums.val[k]'hk := by
          rw [List.getElem_of_eq happ h, List.getElem_append_left hk]
        have : (nums_appended.val[k]'h).val = (nums.val[k]'hk).val := by rw [hval]
        rw [this]; exact hrange' k hk
      · have hlen2 : nums_appended.val.length = nums.val.length + 1 := by
          rw [happ]; simp only [List.length_append, List.length_singleton]
        have hkeq : k = nums.val.length := by omega
        have hval : nums_appended.val[k]'h = x := by
          have he := List.getElem_of_eq happ h
          rw [he]
          rw [List.getElem_append_right (by omega : nums.val.length ≤ k)]
          simp
        have : (nums_appended.val[k]'h).val = x.val := by rw [hval]
        rw [this]; constructor <;> assumption
    have hiff2 := Dev.HasTrailingZeros.has_trailing_zeros_eq nums_appended hlen'app hrange'app
      r_appended happended
    -- from hnums = ok true, evenFrom nums 0 ≥ 2
    have hge1 : Dev.HasTrailingZeros.evenFrom nums 0 ≥ 2 := hiff1.mpr rfl
    -- monotonicity
    have hge2 : Dev.HasTrailingZeros.evenFrom nums_appended 0 ≥ 2 := by
      have := Dev.HasTrailingZeros.evenFrom_zero_le_append nums x nums_appended happ
      omega
    -- conclude r_appended = true
    exact hiff2.mp hge2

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
