import Aegis.AddRungs.Code.Funs

/-
Proof of `spec_8` (add-minimum-number-of-rungs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AddRungs.Ok

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.AddRungs

namespace Dev.AddRungsOk

set_option maxRecDepth 10000

theorem cf_bind_done {σ β : Type} (x : β) (f : ControlFlow σ β → Result β) :
    (ok (done x) >>= f) = f (done x) := bind_tc_ok _ _

/-- The integer value stored by `ofIntCore` is the input, when it is in range. -/
theorem ofIntCore_bv_toInt (n : ℤ) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) n (by
      have : IScalarTy.I64.numBits = 64 := rfl
      rw [this]; constructor <;> omega)).bv.toInt = n := by
  have hnb : IScalarTy.I64.numBits = 64 := rfl
  simp only [IScalar.ofIntCore]
  rw [BitVec.toInt_eq_toNat_bmod]
  show Int.bmod ((n % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) (2 ^ IScalarTy.I64.numBits) = n
  have key : ((n % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = n % 2 ^ 64 := by
    rw [hnb]
    rcases lt_or_ge n 0 with h | h
    · rw [show n % 2 ^ 64 = n + 2 ^ 64 from by
        have hd : n / 2 ^ 64 = -1 := by omega
        omega]
      rw [Int.toNat_of_nonneg (by omega)]
    · rw [show n % 2 ^ 64 = n from by omega]; simp [Int.toNat_of_nonneg h]
  rw [key, hnb]
  have hcast : ((2:ℤ) ^ 64) = ((2 ^ 64 : ℕ) : ℤ) := by push_cast
  rw [hcast, Int.emod_bmod]
  apply Int.bmod_eq_of_le <;> · push_cast; omega

/-- `IScalar.tryMk` returns `ok` when the value is in range. -/
theorem tryMk_eq_ok (n : ℤ) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63) :
    IScalar.tryMk (IScalarTy.I64) n
      = ok (IScalar.ofIntCore n (by
          have : IScalarTy.I64.numBits = 64 := rfl
          rw [this]; constructor <;> omega)) := by
  unfold IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
  have hdec : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    show decide (-2 ^ (64 - 1) ≤ n ∧ n < 2 ^ (64 - 1)) = true
    simp only [decide_eq_true_eq]; constructor <;> omega
  rw [dif_pos hdec]
  rfl

/-- Addition of two in-range `I64` values returns `ok` with the expected value. -/
theorem add_ok (x y : Std.I64)
    (h1 : -2 ^ 63 ≤ x.bv.toInt + y.bv.toInt) (h2 : x.bv.toInt + y.bv.toInt < 2 ^ 63) :
    ∃ z : Std.I64, x + y = ok z ∧ z.bv.toInt = x.bv.toInt + y.bv.toInt := by
  refine ⟨IScalar.ofIntCore (x.bv.toInt + y.bv.toInt) (by
      have : IScalarTy.I64.numBits = 64 := rfl
      rw [this]; constructor <;> omega), ?_, ?_⟩
  · have e := tryMk_eq_ok (x.bv.toInt + y.bv.toInt) h1 h2
    show IScalar.add x y = _
    exact e
  · exact ofIntCore_bv_toInt (x.bv.toInt + y.bv.toInt) h1 h2

/-- Subtraction of two in-range `I64` values returns `ok` with the expected value. -/
theorem sub_ok (x y : Std.I64)
    (h1 : -2 ^ 63 ≤ x.bv.toInt - y.bv.toInt) (h2 : x.bv.toInt - y.bv.toInt < 2 ^ 63) :
    ∃ z : Std.I64, x - y = ok z ∧ z.bv.toInt = x.bv.toInt - y.bv.toInt := by
  refine ⟨IScalar.ofIntCore (x.bv.toInt - y.bv.toInt) (by
      have : IScalarTy.I64.numBits = 64 := rfl
      rw [this]; constructor <;> omega), ?_, ?_⟩
  · exact tryMk_eq_ok (x.bv.toInt - y.bv.toInt) h1 h2
  · exact ofIntCore_bv_toInt (x.bv.toInt - y.bv.toInt) h1 h2

/-- Division of `I64` values with divisor `≥ 1` returns `ok` with the expected value,
  provided the truncated quotient is in range. -/
theorem div_ok (x y : Std.I64) (hy : 1 ≤ y.bv.toInt) (hx : 0 ≤ x.bv.toInt)
    (hq1 : -2 ^ 63 ≤ x.bv.toInt / y.bv.toInt) (hq2 : x.bv.toInt / y.bv.toInt < 2 ^ 63) :
    ∃ z : Std.I64, x / y = ok z ∧ z.bv.toInt = x.bv.toInt / y.bv.toInt := by
  have heq : x / y = IScalar.div x y := rfl
  rw [heq]
  unfold IScalar.div
  have hyne : ((y.bv.toInt : ℤ) != 0) = true := by
    have : (y.bv.toInt : ℤ) ≠ 0 := by omega
    exact decide_eq_true this
  split_ifs with h1 h2
  · -- overflow branch: cond true ⇒ y = -1, contradicts hy
    exfalso
    have hc : (x.bv.toInt : ℤ) = IScalar.min (IScalarTy.I64) ∧
        (y.bv.toInt : ℤ) = -1 := by
      rw [Bool.and_eq_true] at h2
      rw [decide_eq_true_eq, decide_eq_true_eq] at h2
      exact h2
    rcases hc with ⟨_, hy1⟩
    omega
  · refine ⟨(x.bv.sdiv y.bv : BitVec 64)#iscalar, rfl, ?_⟩
    have hsd : (x.bv.sdiv y.bv).toInt = (x.bv.toInt.tdiv y.bv.toInt).bmod (2 ^ 64) :=
      BitVec.toInt_sdiv _ _
    have hteq : x.bv.toInt.tdiv y.bv.toInt = x.bv.toInt / y.bv.toInt :=
      Int.tdiv_eq_ediv_of_nonneg hx
    show (x.bv.sdiv y.bv).toInt = x.bv.toInt / y.bv.toInt
    rw [hsd, hteq]
    apply Int.bmod_eq_of_le
    · have h64 : ((2 ^ 64 : ℕ) : ℤ) = 2 * 2 ^ 63 := by norm_num
      rw [h64]; omega
    · have h64 : ((2 ^ 64 : ℕ) : ℤ) = 2 * 2 ^ 63 := by norm_num
      rw [h64]; omega
  · -- divisionByZero branch: contradicts hyne
    exact absurd hyne (by simpa using h1)

/-- One-step reduction for the Aeneas `loop` combinator. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with | cont y => loop body y | done y => ok y) := by
  conv_lhs => rw [loop]
  rfl

/-- `Slice.index_usize` returns `ok` when the index is in bounds. -/
theorem index_usize_ok {α : Type} (v : Slice α) (i : Usize) (h : i < Slice.len v) :
    Slice.index_usize v i = ok (v[i]) := by
  show (match v[i]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = _
  have hbound : v[i]? = some (v[i]) := by
    simp only [Slice.getElem?_Usize_eq]
    exact (List.getElem_eq_iff h).mp rfl
  rw [hbound]

/-- One reduction step of `add_rungs_loop`. -/
theorem add_rungs_loop_step (rungs : Slice Std.I64) (dist ans prev : Std.I64) (i : Usize) :
    add_rungs_loop rungs dist ans prev i =
      ((add_rungs_loop.body rungs dist ans prev i) >>= fun r => match r with
        | cont y => add_rungs_loop rungs dist y.1 y.2.1 y.2.2
        | done y => ok y) := by
  conv_lhs => rw [add_rungs_loop, loop_step]
  dsimp only
  simp only [add_rungs_loop]
  congr 1
  funext y
  congr 1
  cases y <;> rfl

/-- Incrementing a `Usize` index by one returns `ok` with value increased by one,
provided no wraparound of the word size occurs. -/
theorem usize_add_one (i : Std.Usize) (h : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨(i : ℕ) + 1, h⟩) := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  have hlt : decide ((i : ℕ) + ((1#usize : UScalar UScalarTy.Usize) : ℕ) < 2 ^ UScalarTy.Usize.numBits) = true := by
    show decide ((i : ℕ) + 1 < _) = true
    simp only [decide_eq_true_eq]; omega
  rw [dif_pos hlt]
  rfl

/-- The length of a slice's underlying list is bounded by the word size. -/
theorem slice_length_lt (v : Slice Std.I64) :
    v.val.length < 2 ^ UScalarTy.Usize.numBits := by
  have h := UScalar.hmax v.len
  rwa [Slice.len_val] at h

theorem i64_val_eq (x : Std.I64) : x.val = x.bv.toInt := rfl

theorem slice_get_eq_getD (v : Slice Std.I64) (i : Usize) (h : (i : ℕ) < v.val.length) :
    v[i] = v.val.getD (i : ℕ) (0#i64) := by
  have hb : i < Slice.len v := by
    have : ((i : Usize) : ℕ) < (Slice.len v : ℕ) := by rw [Slice.len_val]; exact h
    exact this
  rw [Slice.getElem_Usize_eq]
  rw [List.getD_eq_getElem]

/-- Main no-overflow lemma for `add_rungs_loop`, by induction on the number of
remaining steps. The invariant keeps `ans` and `prev` within `[0, 10^9]` with
`ans ≤ prev`, and relates `prev` to the previous rung so that the strictly
increading hypothesis yields `gap ≥ 1`. -/
theorem add_rungs_loop_ok (rungs : Slice Std.I64) (dist : Std.I64)
    (hdist1 : 1 ≤ dist.val)
    (hcur : ∀ j : ℕ, j < rungs.val.length →
      (1 : ℤ) ≤ (rungs.val.getD j (0#i64)).val ∧ (rungs.val.getD j (0#i64)).val ≤ 1000000000)
    (hmono : ∀ j : ℕ, j + 1 < rungs.val.length →
      (rungs.val.getD j (0#i64)).val < (rungs.val.getD (j + 1) (0#i64)).val) :
    ∀ (n : ℕ) (i : Usize) (ans prev : Std.I64),
      (n : ℕ) = rungs.val.length - (i : ℕ) →
      (0 ≤ ans.val ∧ ans.val ≤ prev.val ∧ 0 ≤ prev.val ∧ prev.val ≤ 1000000000) →
      ((i : ℕ) = 0 ∧ prev.val = 0) ∨
        (0 < (i : ℕ) ∧ prev.val = (rungs.val.getD ((i : ℕ) - 1) (0#i64)).val) →
      ∃ r : Std.I64, add_rungs_loop rungs dist ans prev i = ok r := by
  have hlen64 : rungs.val.length < 2 ^ UScalarTy.Usize.numBits := slice_length_lt rungs
  intro n
  induction n with
  | zero =>
    intro i ans prev hn hinv hprev
    -- n = 0 ⇒ len ≤ i.val ⇒ loop terminates immediately
    have hge : rungs.val.length ≤ (i : ℕ) := by omega
    have hlt : ¬ ((i : ℕ) < rungs.val.length) := by omega
    rw [add_rungs_loop_step]
    -- body reduces to `ok (done ans)` since the condition is false
    have hlt' : ¬ ((i : Usize) < Slice.len rungs) := by
      intro h
      apply hlt
      have : ((i : Usize) : ℕ) < (Slice.len rungs : ℕ) := h
      rwa [Slice.len_val] at this
    have hbody : add_rungs_loop.body rungs dist ans prev i = ok (done ans) := by
      simp only [add_rungs_loop.body]
      rw [if_neg hlt']
    rw [hbody, cf_bind_done]
    exact ⟨ans, rfl⟩
  | succ n ih =>
    intro i ans prev hn hinv hprev
    -- i.val < len
    have hiv : (i : ℕ) < rungs.val.length := by omega
    have hi : i < Slice.len rungs := by
      have h : ((i : Usize) : ℕ) < (Slice.len rungs : ℕ) := by
        rw [Slice.len_val]; exact hiv
      exact h
    -- abbreviations
    set iv : ℕ := (i : ℕ) with hivdef
    -- cur value
    have hcur_in : (1 : ℤ) ≤ (rungs.val.getD iv (0#i64)).val ∧
        (rungs.val.getD iv (0#i64)).val ≤ 1000000000 := hcur iv hiv
    -- previous value relation (with positivity in the second case)
    have hprev_cases : (prev.val = 0) ∨ (0 < iv ∧ prev.val = (rungs.val.getD (iv - 1) (0#i64)).val) := by
      rcases hprev with ⟨_, hp⟩ | ⟨hpos, hp⟩
      · left; exact hp
      · right; exact ⟨hpos, hp⟩
    -- cur as a Std.I64
    set cur : Std.I64 := rungs.val.getD iv (0#i64) with hcurdef
    -- index_usize returns ok cur
    have hidx : Slice.index_usize rungs i = ok cur := by
      rw [index_usize_ok rungs i hi]
      congr 1
      exact slice_get_eq_getD rungs i hiv
    -- gap computation
    have hcur_v : cur.val = cur.bv.toInt := i64_val_eq cur
    have prev_v : prev.val = prev.bv.toInt := i64_val_eq prev
    obtain ⟨gap, hgap_eq, hgap_val⟩ := sub_ok cur prev
      (by obtain ⟨ha1, ha2, ha3, ha4⟩ := hinv; obtain ⟨hc1, hc2⟩ := hcur_in; rw [← hcur_v, ← prev_v]; omega)
      (by obtain ⟨ha1, ha2, ha3, ha4⟩ := hinv; obtain ⟨hc1, hc2⟩ := hcur_in; rw [← hcur_v, ← prev_v]; omega)
    -- gap ≥ 1
    have hgap_pos : 1 ≤ gap.val := by
      rw [show gap.val = gap.bv.toInt from i64_val_eq gap, hgap_val, ← hcur_v, ← prev_v]
      obtain ⟨hc1, hc2⟩ := hcur_in
      rcases hprev_cases with hp | ⟨hiv_pos, hp⟩
      · -- prev = 0
        omega
      · -- prev = rung iv-1 < rung iv = cur
        have hmono' := hmono (iv - 1) (by omega)
        have hidx1 : iv - 1 + 1 = iv := by omega
        rw [hidx1] at hmono'
        -- hmono' : (rung iv-1).val < (rung iv).val, hp : prev.val = (rung iv-1).val
        -- goal : 1 ≤ cur.val - prev.val, cur.val = (rung iv).val
        have hcur_eq : cur.val = (rungs.val.getD iv (0#i64)).val := by rw [hcurdef]
        omega
    -- index increment
    have hi2 : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    -- the new index value
    set iNew : Std.Usize := ⟨(i : ℕ) + 1, hi2⟩ with hiNewdef
    have hiNew_val : (iNew : ℕ) = (i : ℕ) + 1 := rfl
    -- bound facts reused in both branches
    have hcur_in1 : (1 : ℤ) ≤ cur.val := hcur_in.1
    have hcur_in2 : cur.val ≤ 1000000000 := hcur_in.2
    have hprev_nonneg : 0 ≤ prev.val := hinv.2.2.1
    -- gap.val bounds: 1 ≤ gap.val ≤ 10^9
    have hgap_lo : 1 ≤ gap.val := hgap_pos
    have hgap_hi : gap.val ≤ 1000000000 := by
      rw [show gap.val = gap.bv.toInt from i64_val_eq gap, hgap_val, ← hcur_v, ← prev_v]
      omega
    rw [add_rungs_loop_step]
    -- Goal: `(body rungs dist ans prev i >>= matchfn) = ok r`.
    -- Each branch proves `hbody : body = ok (cont (...))`, then rewrites.
    rcases lt_or_ge dist gap with hgt | hle
    · -- THEN branch: gap > dist
      -- integer-level facts about the operands
      have hGlo : (1 : ℤ) ≤ gap.bv.toInt := by rw [← i64_val_eq gap]; exact hgap_lo
      have hGhi : gap.bv.toInt ≤ 1000000000 := by rw [← i64_val_eq gap]; exact hgap_hi
      have hDlo : (1 : ℤ) ≤ dist.bv.toInt := by rw [← i64_val_eq dist]; exact hdist1
      have hAnsLo : (0 : ℤ) ≤ ans.bv.toInt := by rw [← i64_val_eq ans]; exact hinv.1
      have hOne : (1#i64 : Std.I64).bv.toInt = 1 := rfl
      -- gap - 1 = ok gm
      obtain ⟨gm, hgm_eq, hgm_val⟩ := sub_ok gap (1#i64)
        (by rw [hOne]; omega) (by rw [hOne]; omega)
      have hGmLo : (0 : ℤ) ≤ gm.bv.toInt := by rw [hgm_val, hOne]; omega
      have hGmHi : gm.bv.toInt ≤ 1000000000 := by rw [hgm_val, hOne]; omega
      -- (gap-1)/dist = ok q
      have hQnn : (0 : ℤ) ≤ gm.bv.toInt / dist.bv.toInt :=
        Int.ediv_nonneg hGmLo (by omega)
      have hQle : gm.bv.toInt / dist.bv.toInt ≤ gm.bv.toInt :=
        Int.ediv_le_self dist.bv.toInt hGmLo
      have h63 : (1000000000 : ℤ) < 2 ^ 63 := by norm_num
      obtain ⟨q, hq_eq, hq_val⟩ := div_ok gm dist hDlo hGmLo
        (by omega) (by omega)
      have hQlo : (0 : ℤ) ≤ q.bv.toInt := by rw [hq_val]; omega
      have hQhi : q.bv.toInt ≤ 1000000000 := by rw [hq_val]; omega
      -- ans + q = ok ansNew
      have hAnsHi : ans.bv.toInt ≤ 1000000000 := by
        rw [← i64_val_eq ans]
        have hp : prev.val ≤ 1000000000 := hinv.2.2.2
        omega
      obtain ⟨ansNew, hans_eq, hans_val⟩ := add_ok ans q
        (by omega) (by omega)
      -- Bound facts on the new accumulator (needed for the IH).
      have hbound1 : (0 : ℤ) ≤ ansNew.val ∧ ansNew.val ≤ cur.val ∧
          (0 : ℤ) ≤ cur.val ∧ cur.val ≤ 1000000000 := by
        refine ⟨?_, ?_, by omega, hcur_in2⟩
        · have : ansNew.bv.toInt = ans.bv.toInt + q.bv.toInt := hans_val
          have ha : (0 : ℤ) ≤ ans.bv.toInt := hAnsLo
          have hk : (0 : ℤ) ≤ q.bv.toInt := hQlo
          rw [i64_val_eq ansNew]; omega
        · have hq_le : q.bv.toInt ≤ gap.bv.toInt - 1 := by
            rw [hq_val]
            have : gm.bv.toInt / dist.bv.toInt ≤ gm.bv.toInt := hQle
            have hg1 : gm.bv.toInt = gap.bv.toInt - 1 := by rw [hgm_val, hOne]
            omega
          have hAnsPrev : ans.bv.toInt ≤ prev.bv.toInt := hinv.2.1
          have hgap_eq_val : gap.bv.toInt = cur.bv.toInt - prev.bv.toInt := hgap_val
          rw [i64_val_eq ansNew, i64_val_eq cur]; omega
      have hbound2 : ((iNew : ℕ) = 0 ∧ cur.val = 0) ∨
          (0 < (iNew : ℕ) ∧ cur.val = (rungs.val.getD ((iNew : ℕ) - 1) (0#i64)).val) := by
        right
        refine ⟨?_, ?_⟩
        · omega
        · have : (iNew : ℕ) - 1 = iv := by omega
          rw [this, ← hcurdef]
      -- Propositional reduction of the body to `ok (cont (ansNew, cur, iNew))`.
      have hbody : add_rungs_loop.body rungs dist ans prev i
          = ok (cont (ansNew, cur, iNew)) := by
        simp only [add_rungs_loop.body, if_pos hi, hidx]
        rw [bind_ok, hgap_eq, bind_ok, if_pos (by exact hgt), hgm_eq, bind_ok,
            hq_eq, bind_ok, hans_eq, bind_ok, usize_add_one i hi2]
        simp only [bind_ok]
        rfl
      -- Rewrite the loop step and the body, then peel the outer bind.
      obtain ⟨r, hr⟩ := ih iNew ansNew cur (by omega) hbound1 hbound2
      refine ⟨r, ?_⟩
      rw [hbody, bind_tc_ok]
      exact hr
    · -- ELSE branch: gap ≤ dist
      -- ans_new = ans, prev_new = cur
      have hgap_val' : gap.bv.toInt = cur.bv.toInt - prev.bv.toInt := hgap_val
      have hgap_pos' : (1 : ℤ) ≤ gap.bv.toInt := by rw [← i64_val_eq gap]; exact hgap_pos
      have hAnsPrev : ans.bv.toInt ≤ prev.bv.toInt := by
        rw [← i64_val_eq ans, ← i64_val_eq prev]; exact hinv.2.1
      have hbound1 : (0 : ℤ) ≤ ans.val ∧ ans.val ≤ cur.val ∧
          (0 : ℤ) ≤ cur.val ∧ cur.val ≤ 1000000000 := by
        refine ⟨hinv.1, ?_, by omega, hcur_in2⟩
        have hgap_eq_val : gap.bv.toInt = cur.bv.toInt - prev.bv.toInt := hgap_val
        rw [i64_val_eq ans, i64_val_eq cur]; omega
      have hbound2 : ((iNew : ℕ) = 0 ∧ cur.val = 0) ∨
          (0 < (iNew : ℕ) ∧ cur.val = (rungs.val.getD ((iNew : ℕ) - 1) (0#i64)).val) := by
        right
        refine ⟨?_, ?_⟩
        · omega
        · have : (iNew : ℕ) - 1 = iv := by omega
          rw [this, ← hcurdef]
      -- Propositional reduction of the body to `ok (cont (ans, cur, iNew))`.
      have hbody : add_rungs_loop.body rungs dist ans prev i
          = ok (cont (ans, cur, iNew)) := by
        simp only [add_rungs_loop.body, if_pos hi, hidx]
        rw [bind_ok, hgap_eq, bind_ok, if_neg (by simp only [gt_iff_lt, not_lt]; exact hle),
            usize_add_one i hi2]
        simp only [bind_ok]
        rfl
      obtain ⟨r, hr⟩ := ih iNew ans cur (by omega) hbound1 hbound2
      refine ⟨r, ?_⟩
      rw [hbody, bind_tc_ok]
      exact hr

end Dev.AddRungsOk

end -- Aegis.AddRungs.Ok

/-!
# Specifications of `Aegis.AddRungs.add_rungs`

LeetCode problem `add-minimum-number-of-rungs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AddRungs

open Aegis.AddRungs (add_rungs)

def vals (rungs : Slice Std.I64) : List ℤ := rungs.val.map (fun x => x.val)

def rungAt (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0

def gaps (l : List ℤ) : List ℤ := ((0 :: l).zip l).map (fun p => p.2 - p.1)

def StrictlyIncreasing (l : List ℤ) : Prop := l.Pairwise (· < ·)

def Climbable (l : List ℤ) (d : ℤ) : Prop := ∀ g ∈ gaps l, g ≤ d

noncomputable def sortedUnion (S : Finset ℤ) (l : List ℤ) : List ℤ :=
  (S.val.toList ++ l).mergeSort (fun a b => decide (a ≤ b))

/-- The function returns a result r and r = (rungs[0] - 1) / dist + sum_{i=1}^{len(rungs)-1} ((rungs[i] - rungs[i-1] - 1) / dist), where / denotes integer division (floor for nonnegative operands).
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing (rungs[i] < rungs[i+1] for 0 <= i < len(rungs)-1); 1 <= dist <= 1000000000. -/
theorem spec_1 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = (rungAt (vals rungs) 0 - 1) / dist.val
        + ∑ i ∈ Finset.range (rungs.val.length - 1),
            ((rungAt (vals rungs) (i + 1) - rungAt (vals rungs) i - 1) / dist.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = (rungAt (vals rungs) 0 - 1) / dist.val
        + ∑ i ∈ Finset.range (rungs.val.length - 1),
            ((rungAt (vals rungs) (i + 1) - rungAt (vals rungs) i - 1) / dist.val)) := by
  sorry

/-- The function returns a result r and 0 <= r <= rungs[len(rungs)-1] - len(rungs).
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_2 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      0 ≤ r.val ∧
      r.val ≤ rungAt (vals rungs) (rungs.val.length - 1) - (rungs.val.length : ℤ) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      0 ≤ r.val ∧
      r.val ≤ rungAt (vals rungs) (rungs.val.length - 1) - (rungs.val.length : ℤ)) := by
  sorry

/-- The function returns a result r and r = (rungs[0] - 1) / dist, where / denotes integer division.
  Preconditions: len(rungs) = 1; 1 <= rungs[0] <= 1000000000; 1 <= dist <= 1000000000. -/
theorem spec_3 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : rungs.val.length = 1)
    (hbounds : 1 ≤ rungAt (vals rungs) 0 ∧ rungAt (vals rungs) 0 ≤ 1000000000)
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = (rungAt (vals rungs) 0 - 1) / dist.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : rungs.val.length = 1)
    (hbounds : 1 ≤ rungAt (vals rungs) 0 ∧ rungAt (vals rungs) 0 ≤ 1000000000)
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = (rungAt (vals rungs) 0 - 1) / dist.val) := by
  sorry

/-- The function returns a result r and r = rungs[len(rungs)-1] - len(rungs).
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; dist = 1. -/
theorem spec_4 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : dist.val = 1) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = rungAt (vals rungs) (rungs.val.length - 1) - (rungs.val.length : ℤ) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : dist.val = 1), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      r.val = rungAt (vals rungs) (rungs.val.length - 1) - (rungs.val.length : ℤ)) := by
  sorry

/-- The function returns a result r and r = 0 if and only if rungs[0] <= dist and for every i with 1 <= i < len(rungs), rungs[i] - rungs[i-1] <= dist.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_5 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      (r.val = 0 ↔
        (rungAt (vals rungs) 0 ≤ dist.val ∧
          ∀ i, 1 ≤ i → i < rungs.val.length →
            rungAt (vals rungs) i - rungAt (vals rungs) (i - 1) ≤ dist.val)) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      (r.val = 0 ↔
        (rungAt (vals rungs) 0 ≤ dist.val ∧
          ∀ i, 1 ≤ i → i < rungs.val.length →
            rungAt (vals rungs) i - rungAt (vals rungs) (i - 1) ≤ dist.val))) := by
  sorry

/-- The function returns a result r and there exists a finite set S of positive integers such that S is disjoint from {rungs[0], ..., rungs[len(rungs)-1]}, |S| = r, and if L is the sorted list of the union of S and the rungs, then L[0] <= dist and every adjacent difference L[j+1] - L[j] <= dist for 0 <= j < len(L)-1.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_6 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      ∃ S : Finset ℤ, (∀ x ∈ S, 0 < x) ∧
        (∀ x ∈ S, x ∉ vals rungs) ∧
        (S.card : ℤ) = r.val ∧
        Climbable (sortedUnion S (vals rungs)) dist.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      ∃ S : Finset ℤ, (∀ x ∈ S, 0 < x) ∧
        (∀ x ∈ S, x ∉ vals rungs) ∧
        (S.card : ℤ) = r.val ∧
        Climbable (sortedUnion S (vals rungs)) dist.val) := by
  sorry

/-- The function returns a result r and for every finite set S of positive integers disjoint from the rungs, if inserting S makes the ladder climbable (i.e., in the sorted union L, L[0] <= dist and every adjacent difference L[j+1] - L[j] <= dist), then |S| >= r.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_7 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → (∀ x ∈ S, x ∉ vals rungs) →
        Climbable (sortedUnion S (vals rungs)) dist.val → r.val ≤ (S.card : ℤ) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → (∀ x ∈ S, x ∉ vals rungs) →
        Climbable (sortedUnion S (vals rungs)) dist.val → r.val ≤ (S.card : ℤ)) := by
  sorry

/-- The function returns a result r (it does not overflow, panic, or go out of bounds).
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_8 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r := by
  -- Relate `rungAt (vals rungs) j` to `(rungs.val.getD j 0).val` for in-range `j`.
  have hval : ∀ j : ℕ, j < rungs.val.length →
      rungAt (vals rungs) j = (rungs.val.getD j (0#i64)).val := by
    intro j hj
    unfold rungAt vals
    have hlen' : j < (rungs.val.map (fun x => x.val)).length := by
      simpa using hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hlen', List.getElem_map]
  -- Build the `hcur` hypothesis.
  have hcur : ∀ j : ℕ, j < rungs.val.length →
      (1 : ℤ) ≤ (rungs.val.getD j (0#i64)).val ∧
        (rungs.val.getD j (0#i64)).val ≤ 1000000000 := by
    intro j hj
    have := hbounds j hj
    rw [hval j hj] at this
    exact this
  -- Build the `hmono` hypothesis from strict monotonicity.
  have hmono : ∀ j : ℕ, j + 1 < rungs.val.length →
      (rungs.val.getD j (0#i64)).val < (rungs.val.getD (j + 1) (0#i64)).val := by
    intro j hj
    have hpw : (vals rungs).Pairwise (· < ·) := hinc
    have hlencard : (vals rungs).length = rungs.val.length := by
      unfold vals; rw [List.length_map]
    have hjlen : j < (vals rungs).length := by rw [hlencard]; exact lt_trans (Nat.lt_succ_self j) hj
    have hj1len : j + 1 < (vals rungs).length := by rw [hlencard]; exact hj
    have hmapj : ∀ k : ℕ, k < rungs.val.length →
        rungAt (vals rungs) k = (rungs.val.getD k (0#i64)).val := by
      intro k hk
      have hkmap : k < (rungs.val.map (fun x : Std.I64 => x.val)).length := by
        rw [List.length_map]; exact hk
      unfold rungAt vals
      rw [List.getD_eq_getElem _ _ hkmap, List.getElem_map (fun x : Std.I64 => x.val)
          (h := by rw [List.length_map]; exact hk), List.getD_eq_getElem _ _ hk]
    have hlt : rungAt (vals rungs) j < rungAt (vals rungs) (j + 1) := by
      have hge : (vals rungs)[j]'hjlen < (vals rungs)[j + 1]'hj1len :=
        List.pairwise_iff_getElem.mp hpw j (j + 1) hjlen hj1len (Nat.lt_succ_self j)
      have e1 : rungAt (vals rungs) j = (vals rungs)[j]'hjlen := by
        unfold rungAt; rw [List.getD_eq_getElem _ _ hjlen]
      have e2 : rungAt (vals rungs) (j + 1) = (vals rungs)[j + 1]'hj1len := by
        unfold rungAt; rw [List.getD_eq_getElem _ _ hj1len]
      rw [e1, e2]; exact hge
    rw [hmapj j (lt_trans (Nat.lt_succ_self j) hj),
        hmapj (j + 1) hj] at hlt
    exact hlt
  -- Apply the main no-overflow lemma.
  have := Dev.AddRungsOk.add_rungs_loop_ok rungs dist hdist.1 hcur hmono
    rungs.val.length 0#usize 0#i64 0#i64
    (by simp)
    (by refine ⟨by simp, by simp, by simp, by simp⟩)
    (by left; exact ⟨by simp, by simp⟩)
  simpa using this

theorem spec_8_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r) := by
  sorry

/-- If the function returns r1 for (rungs, dist1) and r2 for (rungs, dist2), then r2 <= r1.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; let dist1 and dist2 be integers with 1 <= dist1 <= dist2 <= 1000000000. -/
theorem spec_9 (rungs : Slice Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (dist1 dist2 : Std.I64)
    (h1 : 1 ≤ dist1.val) (h12 : dist1.val ≤ dist2.val) (h2 : dist2.val ≤ 1000000000)
    (r1 r2 : Std.I64)
    (hr1 : add_rungs rungs dist1 = ok r1) (hr2 : add_rungs rungs dist2 = ok r2) :
    r2.val ≤ r1.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (rungs : Slice Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (dist1 dist2 : Std.I64)
    (h1 : 1 ≤ dist1.val) (h12 : dist1.val ≤ dist2.val) (h2 : dist2.val ≤ 1000000000)
    (r1 r2 : Std.I64)
    (hr1 : add_rungs rungs dist1 = ok r1) (hr2 : add_rungs rungs dist2 = ok r2), r2.val ≤ r1.val) := by
  sorry

/-- Let rungs' = rungs ++ [h]. If the function returns r for (rungs, dist) and r' for (rungs', dist), then r' = r.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000; let h be an integer with rungs[len(rungs)-1] < h <= rungs[len(rungs)-1] + dist and h <= 1000000000. -/
theorem spec_10 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000)
    (h : Std.I64)
    (h1 : rungAt (vals rungs) (rungs.val.length - 1) < h.val)
    (h2 : h.val ≤ rungAt (vals rungs) (rungs.val.length - 1) + dist.val)
    (h3 : h.val ≤ 1000000000)
    (rungs' : Slice Std.I64)
    (hrungs' : rungs'.val = rungs.val ++ [h])
    (r r' : Std.I64)
    (hr : add_rungs rungs dist = ok r) (hr' : add_rungs rungs' dist = ok r') :
    r'.val = r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000)
    (h : Std.I64)
    (h1 : rungAt (vals rungs) (rungs.val.length - 1) < h.val)
    (h2 : h.val ≤ rungAt (vals rungs) (rungs.val.length - 1) + dist.val)
    (h3 : h.val ≤ 1000000000)
    (rungs' : Slice Std.I64)
    (hrungs' : rungs'.val = rungs.val ++ [h])
    (r r' : Std.I64)
    (hr : add_rungs rungs dist = ok r) (hr' : add_rungs rungs' dist = ok r'), r'.val = r.val) := by
  sorry

/-- Let rungs' be a strictly increasing array of positive integers, each at most 1000000000, such that every element of rungs occurs in rungs' and rungs'[len(rungs')-1] = rungs[len(rungs)-1]. If the function returns r for (rungs, dist) and r' for (rungs', dist), then r' <= r.
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000; rungs' is strictly increasing; every element of rungs' is a positive integer <= 1000000000; rungs is a subsequence of rungs'; and rungs'[len(rungs')-1] = rungs[len(rungs)-1]. -/
theorem spec_11 (rungs rungs' : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000)
    (hinc' : StrictlyIncreasing (vals rungs'))
    (hbounds' : ∀ x ∈ vals rungs', 0 < x ∧ x ≤ 1000000000)
    (hsub : (vals rungs).Sublist (vals rungs'))
    (hlast : rungAt (vals rungs') (rungs'.val.length - 1)
      = rungAt (vals rungs) (rungs.val.length - 1))
    (r r' : Std.I64)
    (hr : add_rungs rungs dist = ok r) (hr' : add_rungs rungs' dist = ok r') :
    r'.val ≤ r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (rungs rungs' : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000)
    (hinc' : StrictlyIncreasing (vals rungs'))
    (hbounds' : ∀ x ∈ vals rungs', 0 < x ∧ x ≤ 1000000000)
    (hsub : (vals rungs).Sublist (vals rungs'))
    (hlast : rungAt (vals rungs') (rungs'.val.length - 1)
      = rungAt (vals rungs) (rungs.val.length - 1))
    (r r' : Std.I64)
    (hr : add_rungs rungs dist = ok r) (hr' : add_rungs rungs' dist = ok r'), r'.val ≤ r.val) := by
  sorry

/-- The function returns a result r and r >= the number of indices i with 0 <= i < len(rungs) such that g_i > dist, where g_0 = rungs[0] and g_i = rungs[i] - rungs[i-1] for 1 <= i < len(rungs).
  Preconditions: len(rungs) >= 1; for every i with 0 <= i < len(rungs), 1 <= rungs[i] <= 1000000000; rungs is strictly increasing; 1 <= dist <= 1000000000. -/
theorem spec_12 (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000) :
    ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      (((Finset.range rungs.val.length).filter
          (fun i => dist.val < rungAt (gaps (vals rungs)) i)).card : ℤ) ≤ r.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (rungs : Slice Std.I64) (dist : Std.I64)
    (hlen : 1 ≤ rungs.val.length)
    (hbounds : ∀ i, i < rungs.val.length →
      1 ≤ rungAt (vals rungs) i ∧ rungAt (vals rungs) i ≤ 1000000000)
    (hinc : StrictlyIncreasing (vals rungs))
    (hdist : 1 ≤ dist.val ∧ dist.val ≤ 1000000000), ∃ r : Std.I64, add_rungs rungs dist = ok r ∧
      (((Finset.range rungs.val.length).filter
          (fun i => dist.val < rungAt (gaps (vals rungs)) i)).card : ℤ) ≤ r.val) := by
  sorry

end AegisSpec.AddRungs
