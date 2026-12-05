import Aegis.HasAlternatingBits.Code.Funs
import Aeneas

/-
Proof of `spec_9` (binary-number-with-alternating-bits).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.HasAlternatingBits.AltBound

open scoped BigOperators

namespace Aegis.HasAlternatingBits.AltBound

/-- bitAt m i = (m / 2^i) % 2 -/
def bitAt (m : ℤ) (i : ℕ) : ℤ := (m / (2 : ℤ) ^ i) % 2

/-- The maximal alternating value with bits below position `k`. -/
def Bval (k : ℕ) : ℤ :=
  match k with
  | 0 => 0
  | 1 => 1
  | (n+2) => (2:ℤ)^(n+1) + Bval n

theorem Bval_31 : Bval 31 = 1431655765 := by decide

/-- Two-step recurrence. -/
theorem Bval_succ_succ (n : ℕ) : Bval (n + 2) = (2:ℤ)^(n+1) + Bval n := rfl

theorem Bval_mono : ∀ n : ℕ, Bval n ≤ Bval (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | (m + 2) =>
      have h1 : Bval (m + 1) ≤ Bval (m + 2) := ih (m + 1) (by omega)
      have h2 : Bval m ≤ Bval (m + 1) := ih m (by omega)
      show Bval (m + 2) ≤ Bval (m + 3)
      have e1 : Bval (m + 2) = (2:ℤ)^(m+1) + Bval m := rfl
      have e2 : Bval (m + 3) = (2:ℤ)^(m+2) + Bval (m + 1) := rfl
      rw [e1, e2]
      have hpow : (2:ℤ)^(m+1) ≤ (2:ℤ)^(m+2) := by
        apply pow_le_pow_right₀ <;> norm_num
      omega

/-- `bitAt` is a bit: in `{0,1}` for nonnegative integers. -/
theorem bitAt_nonneg {m : ℤ} (hm : 0 ≤ m) (i : ℕ) : 0 ≤ bitAt m i := by
  unfold bitAt
  apply Int.emod_nonneg
  positivity

theorem bitAt_lt_two {m : ℤ} (hm : 0 ≤ m) (i : ℕ) : bitAt m i < 2 := by
  unfold bitAt
  exact Int.emod_lt_of_pos _ (by norm_num)

/-- The top bit of `x` in `[2^j, 2^(j+1))` is `1`. -/
theorem bitAt_top {x : ℤ} {j : ℕ} (hx1 : (2:ℤ)^j ≤ x) (hx2 : x < 2^(j+1)) :
    bitAt x j = 1 := by
  unfold bitAt
  have hpow : (0:ℤ) < 2^j := by positivity
  have hdiv : x / 2^j = 1 := by
    have hle : x / 2^j < 2 := by
      apply Int.ediv_lt_of_lt_mul hpow
      calc x < 2^(j+1) := hx2
        _ = 2 * 2^j := by ring
    have hge : 1 ≤ x / 2^j := by
      apply Int.le_ediv_of_mul_le hpow
      calc (1:ℤ) * 2^j = 2^j := by ring
        _ ≤ x := hx1
    omega
  rw [hdiv]
  rfl

/-- Lower bits are preserved when we strip the top bit. -/
theorem bitAt_strip {x : ℤ} {j k : ℕ} (hj : j + 1 < k) (hx : x < 2^k) (hx0 : 0 ≤ x)
    (htop : (2:ℤ)^(k-1) ≤ x) :
    bitAt (x - 2^(k-1)) j = bitAt x j := by
  unfold bitAt
  set y := x - (2:ℤ)^(k-1) with hy
  have hy0 : 0 ≤ y := by
    have : (2:ℤ)^(k-1) ≤ x := htop
    omega
  have hylt : y < 2^(k-1) := by
    have : x < 2^k := hx
    have hk : (2:ℤ)^k = 2^(k-1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    omega
  -- x = y + 2^(k-1), and j ≤ k-1
  have hjk : j + 1 ≤ k - 1 := by omega
  have hpow : (2:ℤ)^(k-1) = 2^j * 2^(k-1-j) := by
    rw [← pow_add]; congr 1; omega
  have hx_eq : x = y + 2^j * 2^(k-1-j) := by rw [hy, ← hpow]; ring
  have hne : (2:ℤ)^j ≠ 0 := by positivity
  have hdiv : x / 2^j = y / 2^j + 2^(k-1-j) := by
    rw [hx_eq, Int.add_mul_ediv_left _ _ hne]
  have heven : Even ((2:ℤ)^(k-1-j)) := by
    have : (2:ℤ)^(k-1-j) = 2 * 2^(k-2-j) := by
      rw [← pow_succ']
      congr 1; omega
    rw [this]; exact ⟨2^(k-2-j), by ring⟩
  -- bitAt y j = (y/2^j) % 2, bitAt x j = (x/2^j) % 2
  show y / 2^j % 2 = x / 2^j % 2
  rw [hdiv]
  obtain ⟨t, ht⟩ := heven
  rw [ht]
  have : y / 2^j + (t + t) = y / 2^j + 2 * t := by ring
  rw [this]
  exact (Int.add_mul_emod_self_left _ _ _).symm

/-- If `x` fits in `k` bits and alternates, it is bounded by `Bval k`. -/
theorem alt_bound : ∀ (k : ℕ) (x : ℤ), 0 ≤ x → x < (2:ℤ)^k →
    (∀ i : ℕ, i + 1 < k → bitAt x i ≠ bitAt x (i + 1)) → x ≤ Bval k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx0 hxlt halt
    -- handle k = 0 and k = 1 specially
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hb0 : Bval 0 = 0 := rfl
        simp only [pow_zero] at hxlt; omega
      · have hk1 : k = 1 := by omega
        subst hk1
        have hb1 : Bval 1 = 1 := rfl
        simp only [pow_one] at hxlt
        omega
    -- now k ≥ 2
    rcases lt_or_ge x ((2:ℤ)^(k-1)) with hcase | hcase
    · -- x < 2^(k-1): use IH at k-1
      have halt' : ∀ i : ℕ, i + 1 < k - 1 → bitAt x i ≠ bitAt x (i + 1) := by
        intro i hi; exact halt i (by omega)
      have := ih (k - 1) (by omega) x hx0 (by
        have : (2:ℤ)^(k-1) ≤ 2^k := by
          apply pow_le_pow_right₀ <;> omega
        linarith) halt'
      have hmono := Bval_mono (k - 1)
      have hbk : Bval (k - 1) ≤ Bval k := by
        have he : k - 1 + 1 = k := by omega
        rwa [he] at hmono
      linarith
    · -- x ≥ 2^(k-1): peel top bit
      have hxlt' : x < (2:ℤ)^((k-1)+1) := by rw [show k - 1 + 1 = k by omega]; exact hxlt
      have htop1 : bitAt x (k - 1) = 1 := bitAt_top hcase hxlt'
      -- bit at k-2 is 0 (alternating)
      have htop0 : bitAt x (k - 2) = 0 := by
        have hh := halt (k - 2) (by omega)
        rw [show k - 2 + 1 = k - 1 by omega] at hh
        rw [htop1] at hh
        have hb := bitAt_nonneg hx0 (k - 2)
        have hb2 := bitAt_lt_two hx0 (k - 2)
        omega
      -- x < 2^(k-1) + 2^(k-2)
      have hbound : x < (2:ℤ)^(k-1) + 2^(k-2) := by
        -- x / 2^(k-2) is even and in [2,4), so = 2
        have hk2eq : (2:ℤ)^k = 4 * 2^(k-2) := by
          conv_lhs => rw [show k = (k - 2) + 2 by omega]
          rw [pow_add]; ring
        have hk1eq : (2:ℤ)^(k-1) = 2 * 2^(k-2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_add]; ring
        have hpk2 : (0:ℤ) < 2^(k-2) := by positivity
        -- x / 2^(k-2) ≥ 2 since x ≥ 2^(k-1) = 2*2^(k-2)
        have hge2 : 2 ≤ x / 2^(k-2) := by
          apply Int.le_ediv_of_mul_le hpk2
          calc (2:ℤ) * 2^(k-2) = 2^(k-1) := by rw [hk1eq]
            _ ≤ x := hcase
        -- x / 2^(k-2) < 4 since x < 2^k = 4*2^(k-2)
        have hlt4 : x / 2^(k-2) < 4 := by
          apply Int.ediv_lt_of_lt_mul hpk2
          rw [hk2eq] at hxlt; exact hxlt
        -- even and in [2,4) ⟹ = 2
        have heven : (x / 2^(k-2)) % 2 = 0 := htop0
        have hval : x / 2^(k-2) = 2 := by omega
        -- so x < 3 * 2^(k-2) = 2^(k-1) + 2^(k-2)
        have hdm := Int.ediv_mul_self x (2^(k-2))
        have hmod := Int.emod_nonneg x (show (2:ℤ)^(k-2) ≠ 0 by positivity)
        have hmodlt := Int.emod_lt_of_pos x (show (0:ℤ) < 2^(k-2) by positivity)
        nlinarith [hval, hpk2, hdm, hmod, hmodlt, hk1eq]
      -- define y = x - 2^(k-1), y < 2^(k-2), alternating
      set y := x - (2:ℤ)^(k-1) with hy
      have hy0 : 0 ≤ y := by omega
      have hylt : y < (2:ℤ)^(k-2) := by omega
      have halt'' : ∀ i : ℕ, i + 1 < k - 2 → bitAt y i ≠ bitAt y (i + 1) := by
        intro i hi
        have e1 : bitAt y i = bitAt x i :=
          bitAt_strip (j := i) (k := k) (by omega) hxlt hx0 hcase
        have e2 : bitAt y (i + 1) = bitAt x (i + 1) :=
          bitAt_strip (j := i + 1) (k := k) (by omega) hxlt hx0 hcase
        rw [e1, e2]
        exact halt i (by omega)
      have hyrec : y ≤ Bval (k - 2) := ih (k - 2) (by omega) y hy0 hylt halt''
      -- x = 2^(k-1) + y ≤ 2^(k-1) + Bval(k-2) = Bval k
      have hxrec : x = (2:ℤ)^(k-1) + y := by rw [hy]; ring
      have hBval : Bval k = (2:ℤ)^(k-1) + Bval (k - 2) := by
        rw [show k = (k - 2) + 2 by omega]; rfl
      rw [hxrec, hBval]
      linarith

end Aegis.HasAlternatingBits.AltBound

end -- Aegis.HasAlternatingBits.AltBound

section -- inlined from Aegis.HasAlternatingBits.LoopAlt

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false

namespace Aegis.HasAlternatingBits

/-- Equation/unfolding lemma for the loop. -/
theorem has_alternating_bits_loop.eq (x prev : Std.I64) :
    has_alternating_bits_loop x prev =
      has_alternating_bits_loop.body x prev >>= fun r =>
        match r with
          | cont p => has_alternating_bits_loop p.1 p.2
          | done v => ok v := by
  conv_lhs => rw [has_alternating_bits_loop.eq_def, Aeneas.Std.loop.eq_def]
  simp only [has_alternating_bits_loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- Value of `x % 2` for nonnegative `x`. -/
theorem rem_val (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ y : Std.I64, x % 2#i64 = ok y ∧ y.val = x.val % 2 := by
  refine ⟨(⟨x.bv.srem ((2#i64:Std.I64).bv#iscalar)⟩ : Std.I64), ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem x (2#i64) = _
    unfold Aeneas.Std.IScalar.rem
    norm_num
  · show (x.bv.srem ((2#i64:Std.I64).bv#iscalar)).toInt = x.val % 2
    rw [BitVec.toInt_srem]
    have hv : x.bv.toInt = x.val := rfl
    have h2 : ((2#i64:Std.I64).bv#iscalar : Std.I64).val = 2 := by decide
    show x.val.tmod (((2#i64:Std.I64).bv#iscalar : Std.I64)).val = x.val % 2
    rw [h2, Int.tmod_eq_emod]
    simp [hx]

/-- Value of `x / 2` for nonnegative `x`. -/
theorem div_val (x : Std.I64) (hx : 0 ≤ x.val) :
    ∃ y : Std.I64, x / 2#i64 = ok y ∧ y.val = x.val / 2 := by
  refine ⟨(⟨x.bv.sdiv ((2#i64:Std.I64).bv#iscalar)⟩ : Std.I64), ?_, ?_⟩
  · show Aeneas.Std.IScalar.div x (2#i64) = _
    unfold Aeneas.Std.IScalar.div
    norm_num
  · show (x.bv.sdiv ((2#i64:Std.I64).bv#iscalar)).toInt = x.val / 2
    rw [BitVec.toInt_sdiv]
    have hv : x.bv.toInt = x.val := rfl
    have h2 : ((2#i64:Std.I64).bv#iscalar : Std.I64).val = 2 := by decide
    show (x.val.tdiv 2).bmod (2^64) = x.val / 2
    rw [Int.tdiv_eq_ediv_of_nonneg hx]
    apply Int.bmod_eq_of_le
    · have : (0:ℤ) ≤ x.val / 2 := by omega
      omega
    · have hlt : x.val / 2 < 2^63 := by
        have h := @BitVec.toInt_lt 64 x.bv
        have hval : x.val = x.bv.toInt := rfl
        have hlt2 : x.val < 2^63 := by simpa using h
        omega
      omega

/-- Body equation in the positive case. -/
theorem body_pos (x prev : Std.I64) (hx : 0 < x.val) :
    has_alternating_bits_loop.body x prev =
      (x % 2#i64) >>= fun cur =>
        if cur = prev then ok (done false)
        else (x / 2#i64) >>= fun x1 => ok (cont (x1, cur)) := by
  unfold has_alternating_bits_loop.body
  split
  · rfl
  · rename_i hc
    exfalso
    apply hc
    show (0#i64 : Std.I64) < x
    exact IScalar.lt_imp 0#i64 x hx

/-- Body equation in the nonpositive case. -/
theorem body_nonpos (x prev : Std.I64) (hx : x.val ≤ 0) :
    has_alternating_bits_loop.body x prev = ok (done true) := by
  unfold has_alternating_bits_loop.body
  split
  · rename_i hc
    exfalso
    have key : ∀ a b : Std.I64, a < b ↔ a.val < b.val := by
      intro a b; rfl
    have : 0 < x.val := by
      have h0 : (0#i64 : Std.I64).val = 0 := rfl
      have := (key 0#i64 x).mp hc
      rwa [h0] at this
    omega
  · rfl

/-- Unfolding recursion for the loop. -/
theorem loop_eq (x prev : Std.I64) :
    has_alternating_bits_loop x prev =
      has_alternating_bits_loop.body x prev >>= fun r =>
        match r with
          | cont p => has_alternating_bits_loop p.1 p.2
          | done v => ok v := has_alternating_bits_loop.eq x prev

/-- If `x ≤ 0`, the loop returns `true`. -/
theorem loop_nonpos (x prev : Std.I64) (hx : x.val ≤ 0) :
    has_alternating_bits_loop x prev = ok true := by
  rw [loop_eq, body_nonpos x prev hx]
  simp only [bind_tc_ok]

/-- If `0 < x` and the low bit equals `prev`, the loop returns `false`.
    Here `cur` is the value of `x % 2`. -/
theorem loop_pos_eq (x prev cur : Std.I64) (hx : 0 < x.val)
    (hrem : x % 2#i64 = ok cur) (heq : cur = prev) :
    has_alternating_bits_loop x prev = ok false := by
  rw [loop_eq, body_pos x prev hx, hrem, bind_tc_ok, if_pos heq]
  simp only [bind_tc_ok]

/-- If `0 < x` and the low bit differs from `prev`, the loop recurses.
    `cur` is the value of `x % 2` and `dval` the value of `x / 2`. -/
theorem loop_pos_ne (x prev cur dval : Std.I64) (hx : 0 < x.val)
    (hrem : x % 2#i64 = ok cur) (hdiv : x / 2#i64 = ok dval)
    (hne : cur ≠ prev) :
    has_alternating_bits_loop x prev = has_alternating_bits_loop dval cur := by
  rw [loop_eq, body_pos x prev hx, hrem, bind_tc_ok, if_neg hne, hdiv, bind_tc_ok]
  simp only [bind_tc_ok]

end Aegis.HasAlternatingBits

end -- Aegis.HasAlternatingBits.LoopAlt

section -- inlined from Aegis.HasAlternatingBits.Bridge

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false

namespace Aegis.HasAlternatingBits

open Aegis.HasAlternatingBits.AltBound

/-- `bitAt` of `x / 2` at position `i` is `bitAt` of `x` at position `i+1`. -/
theorem bitAt_shift (x dval : Std.I64) (hx : 0 ≤ x.val) (hdiv : x / 2#i64 = ok dval)
    (i : ℕ) :
    bitAt dval.val i = bitAt x.val (i + 1) := by
  obtain ⟨y, hdiv', hyval⟩ := div_val x hx
  -- both describe the value of x/2
  have hv : dval.val = x.val / 2 := by
    have hdy : dval = y := by
      have heq : (ok dval : Result (Std.I64)) = ok y := by rw [← hdiv, ← hdiv']
      simpa using heq
    rw [hdy, hyval]
  unfold bitAt
  rw [hv]
  have : x.val / 2 / (2:ℤ)^i = x.val / (2^(i+1)) := by
    rw [Int.ediv_ediv_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
    rw [pow_succ]; ring_nf
  rw [this]

/-- Two `I64` values are equal when their `val` fields are equal. -/
theorem i64_val_inj {a b : Std.I64} (h : a.val = b.val) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have : a.val < b.val := hlt
    omega
  · exact heq
  · exfalso
    have : b.val < a.val := hgt
    omega

/-- One unfolding step of the loop when it returns `true` and `x > 0`:
    the low bit `cur` differs from `prev`, the high part is `x/2`, and the
    loop recurses on `x/2` with new previous bit `cur`. -/
theorem loop_step_pos (x prev : Std.I64) (hx : 0 < x.val)
    (hloop : has_alternating_bits_loop x prev = ok true) :
    ∃ cur dval : Std.I64, x % 2#i64 = ok cur ∧ x / 2#i64 = ok dval ∧
      cur.val = x.val % 2 ∧ dval.val = x.val / 2 ∧ cur ≠ prev ∧
      has_alternating_bits_loop dval cur = ok true := by
  -- the low bit
  obtain ⟨cur, hrem, hcurval⟩ := rem_val x (le_of_lt hx)
  obtain ⟨dval, hdiv, hdvalval⟩ := div_val x (le_of_lt hx)
  refine ⟨cur, dval, hrem, hdiv, hcurval, hdvalval, ?_, ?_⟩
  · -- cur ≠ prev, otherwise loop returns false
    intro hcp
    have hfalse : has_alternating_bits_loop x prev = ok false :=
      loop_pos_eq x prev cur (hx) hrem hcp
    rw [hfalse] at hloop
    simp at hloop
  · -- recurse: loop x prev = loop dval cur, so loop dval cur = ok true
    have hne : cur ≠ prev := by
      intro hcp
      have hfalse : has_alternating_bits_loop x prev = ok false :=
        loop_pos_eq x prev cur (hx) hrem hcp
      rw [hfalse] at hloop
      simp at hloop
    have heq : has_alternating_bits_loop x prev = has_alternating_bits_loop dval cur :=
      loop_pos_ne x prev cur dval hx hrem hdiv hne
    rw [heq] at hloop
    exact hloop

/-- If the loop returns `true` and `x` has bit length `k`, then the bits of `x`
    alternate at every position below `k`. -/
theorem loop_alt : ∀ (x prev : Std.I64) (k : ℕ),
    0 < k → (2:ℤ)^(k-1) ≤ x.val → x.val < (2:ℤ)^k →
    has_alternating_bits_loop x prev = ok true →
    ∀ i : ℕ, i + 1 < k → bitAt x.val i ≠ bitAt x.val (i + 1) := by
  intro x prev k
  induction k using Nat.strong_induction_on generalizing x prev with
  | _ k ih =>
    intro hk hlo hhi hloop i hi
    -- x.val ≥ 2^(k-1) ≥ 1, so x > 0
    have hxpos : 0 < x.val := by
      have : (0:ℤ) < 2^(k-1) := by positivity
      omega
    -- handle k = 1: vacuous
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · -- k = 1, so i+1 < 1 impossible
      omega
    -- k ≥ 2
    obtain ⟨cur, dval, hrem, hdiv, hcurval, hdvalval, hcp, hrec⟩ :=
      loop_step_pos x prev hxpos hloop
    -- dval = x/2 has bit length k-1
    have hdval0 : 0 ≤ dval.val := by rw [hdvalval]; omega
    have hk1pos : 0 < k - 1 := by omega
    have hdlo : (2:ℤ)^((k-1)-1) ≤ dval.val := by
      rw [hdvalval]
      have h2 : (2:ℤ)^(k-1) = 2 * 2^(k-1-1) := by
        rw [← pow_succ']; congr 1; omega
      have : (2:ℤ)^(k-1) ≤ x.val := hlo
      omega
    have hdhi : dval.val < (2:ℤ)^(k-1) := by
      rw [hdvalval]
      have h2 : (2:ℤ)^k = 2 * 2^(k-1) := by
        rw [← pow_succ']; congr 1; omega
      have : x.val < (2:ℤ)^k := hhi
      omega
    -- IH applied to dval with bit length k-1
    have hIH := ih (k-1) (by omega) dval cur hk1pos hdlo hdhi hrec
    -- dval > 0 since its bit length k-1 ≥ 1
    have hdvalpos : 0 < dval.val := by
      have : (0:ℤ) < 2^(k-1-1) := by positivity
      omega
    -- bitAt dval.val j = bitAt x.val (j+1)
    have hshift : ∀ j : ℕ, bitAt dval.val j = bitAt x.val (j + 1) := by
      intro j
      exact bitAt_shift x dval (le_of_lt hxpos) hdiv j
    -- the step of the recursion gives the lowest-bit alternation
    obtain ⟨cur2, dval2, hrem2, hdiv2, hcur2val, hdval2val, hcp2, hrec2⟩ :=
      loop_step_pos dval cur hdvalpos hrec
    -- bitAt x.val 1 = cur2.val, and cur2 ≠ cur
    have hb0 : bitAt x.val 1 = cur2.val := by
      rw [← hshift 0]
      unfold bitAt
      simp only [pow_zero]
      rw [Int.ediv_one]
      exact hcur2val.symm
    -- now combine
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · -- i = 0
      subst hi0
      -- goal: bitAt x.val 0 ≠ bitAt x.val 1
      have hx0 : bitAt x.val 0 = x.val % 2 := by unfold bitAt; simp [pow_zero]
      rw [hx0, hb0]
      -- goal: x.val % 2 ≠ cur2.val
      intro hcontra
      -- x.val % 2 = cur.val
      have hcv : x.val % 2 = cur.val := hcurval.symm
      rw [hcv] at hcontra
      exact hcp2 (i64_val_inj hcontra.symm)
    · -- i ≥ 1
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      -- apply IH at j, need j+1 < k-1
      have hjlt : j + 1 < k - 1 := by omega
      have := hIH j hjlt
      -- this : bitAt dval.val j ≠ bitAt dval.val (j+1)
      rw [hshift j, hshift (j+1)] at this
      exact this

/-- Top-level reduction: `has_alternating_bits n` equals the loop started at
    `n / 2` with previous bit `n % 2`. -/
theorem has_alternating_bits_eq_loop (n : Std.I64) (hn : 0 ≤ n.val) :
    ∃ x prev : Std.I64, x.val = n.val / 2 ∧ prev.val = n.val % 2 ∧
      has_alternating_bits n = has_alternating_bits_loop x prev := by
  unfold has_alternating_bits
  obtain ⟨prev, hprev, hprevval⟩ := rem_val n hn
  obtain ⟨x, hx, hxval⟩ := div_val n hn
  refine ⟨x, prev, hxval, hprevval, ?_⟩
  rw [hprev, hx]
  simp

/-- The bits of `n` alternate at every position below its bit length, given
    that the function returns `true`. -/
theorem has_alternating_bits_alt (n : Std.I64) (hn : 1 ≤ n.val)
    (h2 : n.val ≤ 2 ^ 31 - 1)
    (h : has_alternating_bits n = ok true) :
    n.val ≤ 1431655765 := by
  -- reduce to the loop
  obtain ⟨x, prev, hxval, hprevval, heq⟩ := has_alternating_bits_eq_loop n (by omega)
  rw [heq] at h
  -- bit length of n.val
  set m : ℕ := n.val.toNat with hm
  have hmpos : 1 ≤ m := by omega
  set L : ℕ := m.log2 with hL
  have hKbound : 2 ^ L ≤ m ∧ m < 2 ^ (L + 1) := by
    have := Nat.log2_eq_iff (n := m) (k := L) (by omega)
    exact this.mp rfl
  -- K = L + 1 is the bit length of n.val
  have hnval_m : n.val = (m : ℤ) := by
    rw [hm]; exact (Int.toNat_of_nonneg (show (0:ℤ) ≤ n.val by omega)).symm
  have hlo : (2:ℤ)^(L) ≤ n.val := by rw [hnval_m]; exact_mod_cast hKbound.1
  have hhi : n.val < (2:ℤ)^(L + 1) := by rw [hnval_m]; exact_mod_cast hKbound.2
  -- K ≤ 31
  have hK31 : L + 1 ≤ 31 := by
    by_contra hcon
    push_neg at hcon
    -- L + 1 ≥ 32 means 2^(L+1) ≥ 2^32 > n.val bound, but also need from hhi
    have : (2:ℤ)^32 ≤ 2^(L+1) := by
      apply pow_le_pow_right₀ <;> omega
    omega
  rcases Nat.lt_or_ge L 1 with hL1 | hL1
  · -- L = 0, so n.val = 1 (2^0 ≤ m < 2^1 ⟹ m = 1)
    have hL0 : L = 0 := by omega
    have hm1 : m = 1 := by
      have h1 := hKbound.1
      have h2 := hKbound.2
      rw [hL0] at h1 h2
      simp only [pow_zero, pow_one] at h1 h2
      omega
    have hn1 : n.val = 1 := by rw [hnval_m, hm1]; rfl
    rw [hn1]; norm_num
  · -- L ≥ 1, so K = L+1 ≥ 2; apply loop_alt at k = L
    -- x.val = n.val / 2, bit length L-1... actually use loop_alt with k = L
    -- Need IsBitLength x.val L: 2^(L-1) ≤ x.val < 2^L
    have hxpos : 0 < x.val := by
      rw [hxval]
      have hln : (2:ℤ)^L ≤ n.val := hlo
      have hLpos : (2:ℤ) ≤ 2^L := by
        calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ 2^L := by apply pow_le_pow_right₀ <;> omega
      omega
    have hxlo : (2:ℤ)^(L-1) ≤ x.val := by
      rw [hxval]
      have h2 : (2:ℤ)^L = 2 * 2^(L-1) := by
        rw [← pow_succ']; congr 1; omega
      have : (2:ℤ)^L ≤ n.val := hlo
      omega
    have hxhi : x.val < (2:ℤ)^L := by
      rw [hxval]
      have h2 : (2:ℤ)^(L+1) = 2 * 2^L := by rw [← pow_succ']
      have : n.val < (2:ℤ)^(L+1) := hhi
      omega
    -- apply loop_alt to x, prev, L
    have halt := loop_alt x prev L (by omega) hxlo hxhi h
    -- halt : ∀ i, i+1 < L → bitAt x.val i ≠ bitAt x.val (i+1)
    -- relate to n.val: bitAt x.val i = bitAt n.val (i+1)
    have hshift : ∀ i : ℕ, bitAt x.val i = bitAt n.val (i + 1) := by
      intro i
      obtain ⟨y, hdivy, hdivval⟩ := div_val n (by omega)
      have hyx : y = x := i64_val_inj (by rw [hdivval, hxval])
      rw [hyx] at hdivy
      exact bitAt_shift n x (by omega) hdivy i
    -- position-0 alternation from the first loop step
    obtain ⟨cur, dval, hrem, hdiv, hcurval, hdvalval, hcp, hrec⟩ :=
      loop_step_pos x prev hxpos h
    -- bitAt n.val 0 = prev.val, bitAt n.val 1 = bitAt x.val 0 = cur.val
    have hn0 : bitAt n.val 0 = prev.val := by
      unfold bitAt
      simp only [pow_zero, Int.ediv_one]
      exact hprevval.symm
    have hn1 : bitAt n.val 1 = cur.val := by
      have hs := hshift 0
      have hx0 : bitAt x.val 0 = x.val % 2 := by unfold bitAt; simp [pow_zero]
      rw [← hs, hx0, hcurval]
    have hb0 : bitAt n.val 0 ≠ bitAt n.val 1 := by
      rw [hn0, hn1]
      intro hcontra
      exact hcp (i64_val_inj hcontra.symm)
    -- combine into full alternation for n.val below bit length L+1
    have haltN : ∀ i : ℕ, i + 1 < L + 1 → bitAt n.val i ≠ bitAt n.val (i + 1) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0; exact hb0
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hjlt : j + 1 < L := by omega
        have hj := halt j hjlt
        -- bitAt x.val j ≠ bitAt x.val (j+1)
        rw [hshift j, hshift (j + 1)] at hj
        exact hj
    -- apply alt_bound at k = L + 1
    have hbd : n.val ≤ Bval (L + 1) :=
      alt_bound (L + 1) n.val (by omega) hhi haltN
    -- monotonicity: Bval (L+1) ≤ Bval 31
    have hmono : ∀ a b : ℕ, a ≤ b → Bval a ≤ Bval b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_refl _
      | succ b hb ih => exact le_trans ih (Bval_mono b)
    have : Bval (L + 1) ≤ Bval 31 := hmono (L + 1) 31 (by omega)
    rw [Bval_31] at this
    omega

end Aegis.HasAlternatingBits

end -- Aegis.HasAlternatingBits.Bridge

/-!
# Specifications of `Aegis.HasAlternatingBits.has_alternating_bits`

LeetCode problem `binary-number-with-alternating-bits`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.HasAlternatingBits

  def bitAt (m : ℤ) (i : ℕ) : ℤ := (m / (2 : ℤ) ^ i) % 2

  def IsBitLength (m : ℤ) (k : ℕ) : Prop :=
    0 < k ∧ (2 : ℤ) ^ (k - 1) ≤ m ∧ m < (2 : ℤ) ^ k

  def AlternatesUpTo (m : ℤ) (k : ℕ) : Prop :=
    ∀ i : ℕ, i + 1 < k → bitAt m i ≠ bitAt m (i + 1)

  def HasAlternatingDigits (m : ℤ) : Prop :=
    ∀ k : ℕ, IsBitLength m k → AlternatesUpTo m k

  def pow2DivThree (k : ℕ) : ℤ := ((2 : ℤ) ^ (k + 1)) / 3

  lemma i64_val_bounds (n : Aeneas.Std.I64) : -2 ^ 63 ≤ n.val ∧ n.val ≤ 2 ^ 63 - 1 := by
    have h1 := @BitVec.le_toInt 64 n.bv
    have h2 := @BitVec.toInt_lt 64 n.bv
    simp only [Aeneas.Std.IScalar.val] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    omega

  def i64OfInt (x : ℤ) (h : -2 ^ 63 ≤ x ∧ x ≤ 2 ^ 63 - 1) : Aeneas.Std.I64 :=
    Aeneas.Std.I64.ofInt x (by
      have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -2 ^ 63 := by decide
      have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := by decide
      omega)

  def halfI64 (n : Aeneas.Std.I64) : Aeneas.Std.I64 :=
    i64OfInt (n.val / 2) (by
      have hb := i64_val_bounds n
      omega)

  def doubleI64 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : 2 * n.val ≤ 2 ^ 31 - 1) :
      Aeneas.Std.I64 :=
    i64OfInt (2 * n.val) (by omega)

  /-- The call has_alternating_bits n returns a result r (it does not fail), and r = true if and only if the following holds: let k be the unique positive integer with 2^(k-1) <= n < 2^k, and for 0 <= i < k let bit_i = (n / 2^i) mod 2 (integer division and remainder). Then for every i with 0 <= i < k-1, bit_i != bit_{i+1}.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
        (r = true ↔ HasAlternatingDigits n.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r ∧
          (r = true ↔ HasAlternatingDigits n.val)) := by
    sorry

  /-- The call has_alternating_bits n returns a result of type Bool; it does not fail.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits n = ok r) := by
    sorry

  /-- The call has_alternating_bits n returns true.
    Preconditions: n = 1. -/
  theorem spec_3 (n : Aeneas.Std.I64) (hn : n.val = 1) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok true := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), Aegis.HasAlternatingBits.has_alternating_bits n = ok true) := by
    sorry

  /-- The call has_alternating_bits n returns false.
    Preconditions: n = 3. -/
  theorem spec_4 (n : Aeneas.Std.I64) (hn : n.val = 3) :
      Aegis.HasAlternatingBits.has_alternating_bits n = ok false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 3), Aegis.HasAlternatingBits.has_alternating_bits n = ok false) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (n / 2) returns a result equal to true, where n / 2 is integer division.
    Preconditions: 2 <= n <= 2^31 - 1. -/
  theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (halfI64 n) = ok r ∧ r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then has_alternating_bits (2*n) returns a result equal to true.
    Preconditions: 1 <= n, n is odd, and 2*n <= 2^31 - 1. -/
  theorem spec_6 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
      (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
        r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val)
        (hodd : ∃ q : ℤ, n.val = 2 * q + 1) (h2 : 2 * n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ r, Aegis.HasAlternatingBits.has_alternating_bits (doubleI64 n h1 h2) = ok r ∧
          r = true) := by
    sorry

  /-- If has_alternating_bits n returns true, then for every i with 0 <= i <= k-3, where k is the unique positive integer with 2^(k-1) <= n < 2^k, we have ((n / 2^i) mod 2) = ((n / 2^(i+2)) mod 2).
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_7 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∀ k : ℕ, IsBitLength n.val k → ∀ i : ℕ, i + 3 ≤ k → bitAt n.val i = bitAt n.val (i + 2)) := by
    sorry

  /-- If has_alternating_bits n returns true, then there exists an integer k with 1 <= k <= 31 such that 2^(k-1) <= n < 2^k and n = floor(2^(k+1) / 3), where floor is the greatest integer not exceeding the rational value.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_8 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧ IsBitLength n.val k ∧ n.val = pow2DivThree k) := by
    sorry

  /-- If has_alternating_bits n returns true, then n <= 1431655765.
    Preconditions: 1 <= n <= 2^31 - 1. -/
  theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
      (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true) :
      n.val ≤ 1431655765 := by
    exact Aegis.HasAlternatingBits.has_alternating_bits_alt n h1 h2 h

  theorem spec_9_neg :
      ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 31 - 1)
        (h : Aegis.HasAlternatingBits.has_alternating_bits n = ok true), n.val ≤ 1431655765) := by
    sorry

  end AegisSpec.HasAlternatingBits
