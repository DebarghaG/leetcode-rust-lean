import Aegis.BulbSwitch.Code.Funs

/-
Proof of `spec_10` (bulb-switcher).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BulbSwitch.Helpers

/-!
# Helper lemmas for `Aegis.BulbSwitch.bulb_switch`

Low-level computational lemmas about the integer scalar arithmetic and the
fixed-point loop used to compute the integer square root.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BulbSwitch

theorem i64_val_lt (r : Std.I64) : r.val < 2 ^ 63 :=
  BitVec.toInt_lt (w := 64) (x := r.bv)

theorem i64_neg_le (r : Std.I64) : -2 ^ 63 ≤ r.val :=
  BitVec.le_toInt (w := 64) (x := r.bv)

theorem check_bounds_eq_true_of_range (x : ℤ)
    (h1 : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x)
    (h2 : x < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
  rw [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq]
  exact ⟨h1, h2⟩

theorem mul_eq (x y : Std.I64)
    (hr : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x.val * y.val)
    (hr' : x.val * y.val < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    ∃ u : Std.I64, (x * y : Result Std.I64) = ok u ∧ u.val = x.val * y.val := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (x.val * y.val) = true :=
    check_bounds_eq_true_of_range _ hr hr'
  have hbnd : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x.val * y.val ∧
      x.val * y.val < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := ⟨hr, hr'⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore (x.val * y.val) hbnd, ?_, ?_⟩
  · unfold HMul.hMul Aeneas.Std.instHMulIScalarResult Aeneas.Std.IScalar.mul
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    dsimp only
    simp only [hcb, _root_.dite_true, Result.ofOption]
    rfl
  · show (Aeneas.Std.IScalar.ofIntCore (x.val * y.val) hbnd).val = x.val * y.val
    exact Aeneas.Std.IScalar.ofInt_val_eq hbnd

theorem add_one_eq (r : Std.I64) (hr : 0 ≤ r.val) (hrb : r.val + 1 < 2 ^ 63) :
    ∃ w : Std.I64, (r + 1#i64 : Result Std.I64) = ok w ∧ w.val = r.val + 1 := by
  have hcb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (r.val + 1) = true := by
    rw [Aeneas.Std.IScalar.check_bounds, decide_eq_true_eq]
    have h1 : (-2:ℤ) ^ (64 - 1) ≤ r.val := i64_neg_le r
    have h2 : r.val < (2:ℤ) ^ (64 - 1) := i64_val_lt r
    have h1' : (-2:ℤ) ^ (64 - 1) = -9223372036854775808 := by norm_num
    have h2' : (2:ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    rw [h1'] at h1; rw [h2'] at h2
    show (-2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ r.val + 1 ∧
      r.val + 1 < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)
    have h3 : (-2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = -9223372036854775808 := by
      show (-2:ℤ) ^ (64 - 1) = -9223372036854775808; norm_num
    have h4 : (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      show (2:ℤ) ^ (64 - 1) = 9223372036854775808; norm_num
    rw [h3, h4]
    constructor <;> linarith
  have hbnd : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ r.val + 1 ∧
      r.val + 1 < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    have h3 : (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      show (2:ℤ) ^ (64 - 1) = 9223372036854775808; norm_num
    rw [h3]; constructor <;> linarith
  refine ⟨Aeneas.Std.IScalar.ofIntCore (r.val + 1) hbnd, ?_, ?_⟩
  · unfold HAdd.hAdd Aeneas.Std.instHAddIScalarResult Aeneas.Std.IScalar.add
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    have hv1 : (1#i64 : Std.I64).val = 1 := rfl
    dsimp only
    rw [hv1]
    simp only [hcb, _root_.dite_true, Result.ofOption]
    rfl
  · show (Aeneas.Std.IScalar.ofIntCore (r.val + 1) hbnd).val = r.val + 1
    exact Aeneas.Std.IScalar.ofInt_val_eq hbnd

theorem body_done (n r : Std.I64) (hr : 0 ≤ r.val) (hrb : r.val + 1 < 2 ^ 63)
    (hrn : r.val ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (h : ¬ ((r.val + 1) * (r.val + 1) ≤ n.val)) :
    bulb_switch_loop.body n r = ok (done r) := by
  obtain ⟨w, hw, hwv⟩ := add_one_eq r hr hrb
  have hpow : (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    show (2:ℤ) ^ (64 - 1) = 9223372036854775808; norm_num
  have hrub : r.val + 1 ≤ 1000000001 := by linarith
  have hw1 : (r.val + 1) * (r.val + 1) < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    rw [hpow]; nlinarith [hrub, hr]
  have hw2 : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (r.val + 1) * (r.val + 1) := by
    rw [hpow]; nlinarith [hr]
  obtain ⟨u, hu, huv⟩ := mul_eq w w (by rw [hwv]; exact hw2) (by rw [hwv]; exact hw1)
  have hun : ¬ (u ≤ n) := by
    intro hle
    apply h
    have : u.val ≤ n.val := hle
    rw [huv, hwv] at this; exact this
  unfold bulb_switch_loop.body
  show (r + 1#i64) >>= (fun i => (i * i) >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r))
      = ok (done r)
  rw [hw]
  rw [show ((ok w : Result Std.I64) >>= (fun i => (i * i) >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r)))
      = ((w * w : Result Std.I64)) >>= fun i1 => if i1 ≤ n then ok (cont w) else ok (done r) from
      Std.pure_bind w _]
  rw [hu]
  rw [show ((ok u : Result Std.I64) >>= fun i1 => if i1 ≤ n then ok (cont w) else ok (done r))
      = (if u ≤ n then ok (cont w) else ok (done r)) from Std.pure_bind u _]
  rw [if_neg hun]

theorem body_cont (n r : Std.I64) (hr : 0 ≤ r.val) (hrb : r.val + 1 < 2 ^ 63)
    (hrn : r.val ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hc : ((r.val + 1) * (r.val + 1) ≤ n.val)) :
    ∃ i : Std.I64, bulb_switch_loop.body n r = ok (cont i) ∧ i.val = r.val + 1 := by
  obtain ⟨w, hw, hwv⟩ := add_one_eq r hr hrb
  have hpow : (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    show (2:ℤ) ^ (64 - 1) = 9223372036854775808; norm_num
  have hrub : r.val + 1 ≤ 1000000001 := by linarith
  have hw1 : (r.val + 1) * (r.val + 1) < (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    rw [hpow]; nlinarith [hrub, hr]
  have hw2 : -(2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (r.val + 1) * (r.val + 1) := by
    rw [hpow]; nlinarith [hr]
  obtain ⟨u, hu, huv⟩ := mul_eq w w (by rw [hwv]; exact hw2) (by rw [hwv]; exact hw1)
  have hle : u ≤ n := by
    show u.val ≤ n.val
    rw [huv, hwv]; exact hc
  refine ⟨w, ?_, hwv⟩
  unfold bulb_switch_loop.body
  show (r + 1#i64) >>= (fun i => (i * i) >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r))
      = ok (cont w)
  rw [hw]
  rw [show ((ok w : Result Std.I64) >>= (fun i => (i * i) >>= fun i1 => if i1 ≤ n then ok (cont i) else ok (done r)))
      = ((w * w : Result Std.I64)) >>= fun i1 => if i1 ≤ n then ok (cont w) else ok (done r) from
      Std.pure_bind w _]
  rw [hu]
  rw [show ((ok u : Result Std.I64) >>= fun i1 => if i1 ≤ n then ok (cont w) else ok (done r))
      = (if u ≤ n then ok (cont w) else ok (done r)) from Std.pure_bind u _]
  rw [if_pos hle]

theorem loop_done (n r x : Std.I64)
    (h : bulb_switch_loop.body n r = ok (done x)) :
    bulb_switch_loop n r = ok x := by
  conv_lhs => unfold bulb_switch_loop loop
  rw [h]
  simp only [Std.pure_bind]

theorem loop_cont (n r x : Std.I64)
    (h : bulb_switch_loop.body n r = ok (cont x)) :
    bulb_switch_loop n r = bulb_switch_loop n x := by
  conv_lhs => unfold bulb_switch_loop loop
  rw [h]
  simp only [Std.pure_bind]
  rfl

/-- The loop computes the integer square root of `n`, provided it starts from a
state `r` with `0 ≤ r ≤ √n`.  The result value is `Nat.sqrt n`. -/
theorem bulb_switch_loop_eq (n : Std.I64) (hn0 : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∀ (k : ℕ) (r : Std.I64), Nat.sqrt n.val.toNat - r.val.toNat ≤ k →
      0 ≤ r.val → r.val.toNat ≤ Nat.sqrt n.val.toNat →
      ∃ s : Std.I64, bulb_switch_loop n r = ok s ∧ s.val = Nat.sqrt n.val.toNat := by
  have hpow : (2:ℤ) ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
    show (2:ℤ) ^ (64 - 1) = 9223372036854775808; norm_num
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro r hmeasure hr0 hr_le
    -- bound on r.val to ensure r.val + 1 < 2^63
    have hr_le_n : r.val ≤ n.val := by
      have hnat : r.val.toNat ≤ n.val.toNat := le_trans hr_le (Nat.sqrt_le_self _)
      have hrz : (r.val.toNat : ℤ) = r.val := Int.toNat_of_nonneg hr0
      have hnz : (n.val.toNat : ℤ) = n.val := Int.toNat_of_nonneg hn0
      have : (r.val.toNat : ℤ) ≤ (n.val.toNat : ℤ) := by exact_mod_cast hnat
      rw [hrz, hnz] at this; exact this
    have hrb : r.val + 1 < 2 ^ 63 := by
      have hn_le : n.val ≤ 1000000000 := hn_ub
      have : r.val ≤ 1000000000 := le_trans hr_le_n hn_le
      nlinarith
    have hn_le10 : n.val ≤ 1000000000 := hn_ub
    -- relate n.val and n.val.toNat
    have hnto : (n.val.toNat : ℤ) = n.val := Int.toNat_of_nonneg hn0
    by_cases hc : ((r.val + 1) * (r.val + 1) ≤ n.val)
    · -- continue case
      obtain ⟨i, hbody, hiv⟩ := body_cont n r hr0 hrb hr_le_n hn_le10 hc
      rw [loop_cont n r i hbody]
      -- new state i with i.val = r.val + 1, measure decreases
      have hi_le : i.val.toNat ≤ Nat.sqrt n.val.toNat := by
        -- from hc : (r+1)^2 ≤ n, so r+1 ≤ sqrt n
        have hnat : (r.val.toNat + 1) * (r.val.toNat + 1) ≤ n.val.toNat := by
          have hz : ((r.val.toNat + 1 : ℕ) : ℤ) * ((r.val.toNat + 1 : ℕ) : ℤ) ≤ (n.val.toNat : ℤ) := by
            have hrz : ((r.val.toNat : ℕ) : ℤ) = r.val := Int.toNat_of_nonneg hr0
            rw [hnto]
            push_cast
            rw [hrz]
            exact hc
          exact_mod_cast hz
        have hiv' : i.val.toNat = r.val.toNat + 1 := by omega
        rw [hiv']
        exact Nat.le_sqrt.mpr hnat
      have hmeasure' : Nat.sqrt n.val.toNat - i.val.toNat < k := by
        have hiv' : i.val.toNat = r.val.toNat + 1 := by
          have : i.val = r.val + 1 := hiv
          omega
        omega
      have hi0 : 0 ≤ i.val := by rw [hiv]; linarith
      obtain ⟨s, hs, hsv⟩ := IH (Nat.sqrt n.val.toNat - i.val.toNat) hmeasure' i
        le_rfl hi0 hi_le
      exact ⟨s, hs, hsv⟩
    · -- stop case
      rw [loop_done n r r (body_done n r hr0 hrb hr_le_n hn_le10 hc)]
      refine ⟨r, rfl, ?_⟩
      -- r = sqrt n: r ≤ sqrt n (carried), and (r+1)^2 > n ⟹ sqrt n ≤ r
      have hstop_nat : ¬ ((r.val.toNat + 1) * (r.val.toNat + 1) ≤ n.val.toNat) := by
        intro hle
        apply hc
        have hrz : ((r.val.toNat : ℕ) : ℤ) = r.val := Int.toNat_of_nonneg hr0
        have hz : ((r.val.toNat + 1 : ℕ) : ℤ) * ((r.val.toNat + 1 : ℕ) : ℤ) ≤ (n.val.toNat : ℤ) := by
          exact_mod_cast hle
        rw [hnto] at hz
        push_cast at hz
        rw [hrz] at hz
        nlinarith [hz]
      have hge : Nat.sqrt n.val.toNat ≤ r.val.toNat := by
        by_contra hlt
        push_neg at hlt
        exact hstop_nat (Nat.le_sqrt.mp hlt)
      have : r.val.toNat = Nat.sqrt n.val.toNat := by omega
      have hrv : r.val = (r.val.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      show r.val = (Nat.sqrt n.val.toNat : ℤ)
      rw [hrv, this]

/-- `bulb_switch n` returns `Nat.sqrt n` for nonnegative `n` bounded by `10^9`. -/
theorem bulb_switch_eq_sqrt (n : Std.I64) (hn0 : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ s : Std.I64, bulb_switch n = ok s ∧ s.val = Nat.sqrt n.val.toNat := by
  by_cases hpos : n ≤ 0#i64
  · refine ⟨0#i64, ?_, ?_⟩
    · unfold bulb_switch; rw [if_pos hpos]
    · show (0#i64).val = Nat.sqrt (n.val.toNat)
      have hn_eq : n.val = 0 := le_antisymm (by exact_mod_cast hpos) hn0
      rw [hn_eq]; rfl
  unfold bulb_switch
  rw [if_neg hpos]
  obtain ⟨s, hs, hsv⟩ := bulb_switch_loop_eq n (by omega : (0:ℤ) ≤ n.val) hn_ub
    (Nat.sqrt n.val.toNat) (0#i64) le_rfl (by simp) (by simp)
  exact ⟨s, hs, hsv⟩

theorem sqrt_of_square (N : ℕ) (hN : 1 ≤ N) (hsq : ∃ a, N = a * a) :
    Nat.sqrt N = Nat.sqrt (N - 1) + 1 := by
  obtain ⟨a, ha⟩ := hsq
  have ha1 : 1 ≤ a := by nlinarith [ha, hN]
  set s := Nat.sqrt (N - 1) with hs
  have hs_lo : s * s ≤ N - 1 := Nat.sqrt_le _
  have hs_hi : N - 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hN_le : N ≤ (s + 1) * (s + 1) := by
    have hlt : N - 1 + 1 ≤ (s + 1) * (s + 1) := Nat.succ_le_of_lt hs_hi
    omega
  have hsqrtN : Nat.sqrt N = a := by
    rw [ha]; rw [show a * a = a ^ 2 by ring]; exact Nat.sqrt_eq' a
  have h1 : a ≤ s + 1 := by nlinarith [ha, hN_le]
  have hss : s * s < a * a := by
    have : s * s ≤ a * a - 1 := by rw [← ha]; exact hs_lo
    have ha2 : 1 ≤ a * a := by nlinarith [ha1]
    omega
  have h2 : s < a := by
    by_contra hc
    push_neg at hc
    nlinarith [hc, hss]
  have hsa : s + 1 = a := by omega
  rw [hsqrtN, ← hsa]

theorem sqrt_of_not_square (N : ℕ) (hN : 1 ≤ N) (hsq : ¬ ∃ a, N = a * a) :
    Nat.sqrt N = Nat.sqrt (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set s := Nat.sqrt M with hs
  have hs_lo : s * s ≤ M := Nat.sqrt_le _
  have hs_hi : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hN_lt : M + 1 < (s + 1) * (s + 1) := by
    rcases Nat.lt_or_ge (M + 1) ((s + 1) * (s + 1)) with h | h
    · exact h
    · have hEq : M + 1 = (s + 1) * (s + 1) := le_antisymm (by omega) h
      exact absurd ⟨s + 1, hEq⟩ hsq
  have hs_lo_N : s * s ≤ M + 1 := le_trans hs_lo (Nat.le_succ M)
  apply le_antisymm
  · have : Nat.sqrt (M + 1) < s + 1 := Nat.sqrt_lt.mpr hN_lt
    omega
  · rw [Nat.le_sqrt]; exact hs_lo_N

end Aegis.BulbSwitch

end -- Aegis.BulbSwitch.Helpers

/-!
# Specifications of `Aegis.BulbSwitch.bulb_switch`

LeetCode problem `bulb-switcher`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BulbSwitch

open Aegis.BulbSwitch (bulb_switch)

def isSquare (z : ℤ) : Prop := ∃ k : ℤ, z = k * k

noncomputable def squareCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun (i : ℕ) => isSquare (i : ℤ))).card

noncomputable def posDivisorCount (i : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 i).filter (fun d => d ∣ i)).card

noncomputable def oddDivisorCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter (fun i => Odd (posDivisorCount i))).card

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n for which there exists an integer k such that i = k*k. Equivalently, r is the number of perfect squares in the interval [1, n] (this count is 0 when n = 0).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_1 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (squareCount n.val.toNat : ℤ) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (squareCount n.val.toNat : ℤ)) := by
  sorry

/-- For every n with 0 <= n <= 1000000000, the call bulb_switch(n) returns some result r; it does not fail, panic, or overflow.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_2 (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000) :
    ∃ r : Std.I64, bulb_switch n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000), ∃ r : Std.I64, bulb_switch n = ok r) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, 0 <= r <= n and r <= 31622.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_3 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), 0 ≤ r.val ∧ r.val ≤ n.val ∧ r.val ≤ 31622) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r*r <= n.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_4 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val * r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val * r.val ≤ n.val) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, n < (r+1)*(r+1).
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_5 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    n.val < (r.val + 1) * (r.val + 1) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), n.val < (r.val + 1) * (r.val + 1)) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 0 if and only if n = 0.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_6 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 0 ↔ n.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 0 ↔ n.val = 0) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r = 1 if and only if 1 <= n <= 3.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_7 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = 1 ↔ 1 ≤ n.val ∧ n.val ≤ 3) := by
  sorry

/-- Whenever bulb_switch(n) returns a result r, r equals the number of integers i with 1 <= i <= n whose number of positive divisors is odd.
  Preconditions: 0 <= n <= 1000000000. -/
theorem spec_8 (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r) :
    r.val = (oddDivisorCount n.val.toNat : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n r : Std.I64) (hn : 0 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hr : bulb_switch n = ok r), r.val = (oddDivisorCount n.val.toNat : ℤ)) := by
  sorry

/-- If bulb_switch(a) returns ra and bulb_switch(b) returns rb, then ra <= rb.
  Preconditions: 0 <= a <= b <= 1000000000. -/
theorem spec_9 (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb) :
    ra.val ≤ rb.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b ra rb : Std.I64) (ha : 0 ≤ a.val) (hab : a.val ≤ b.val)
    (hb_ub : b.val ≤ 1000000000) (hra : bulb_switch a = ok ra) (hrb : bulb_switch b = ok rb), ra.val ≤ rb.val) := by
  sorry

/-- If bulb_switch(n) returns r and bulb_switch(n-1) returns rprev, then r = rprev + 1 when n is a perfect square (that is, when n = k*k for some integer k), and r = rprev otherwise.
  Preconditions: 1 <= n <= 1000000000. -/
theorem spec_10 (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev) :
    (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val) := by
  -- compute sqrt values from the bulb_switch results
  have hn0 : 1 ≤ n.val := hn
  obtain ⟨s, hs, hsv⟩ := Aegis.BulbSwitch.bulb_switch_eq_sqrt n (by omega) hn_ub
  obtain ⟨s', hs', hsv'⟩ := Aegis.BulbSwitch.bulb_switch_eq_sqrt m (by omega) (by omega)
  -- r.val = sqrt n, rprev.val = sqrt m
  have hr_eq : r.val = Nat.sqrt n.val.toNat := by
    have : (ok r : Result Std.I64) = ok s := by rw [← hr, hs]
    have hrs : r = s := Result.ok.injEq.mp this
    rw [hrs, hsv]
  have hrprev_eq : rprev.val = Nat.sqrt m.val.toNat := by
    have : (ok rprev : Result Std.I64) = ok s' := by rw [← hrprev, hs']
    have hrs : rprev = s' := Result.ok.injEq.mp this
    rw [hrs, hsv']
  -- m.val.toNat = n.val.toNat - 1
  have hmtoNat : m.val.toNat = n.val.toNat - 1 := by omega
  constructor
  · intro hsq
    -- isSquare n.val → sqrt n = sqrt (n-1) + 1
    obtain ⟨k, hk⟩ := hsq
    -- n.val ≥ 0, so n.val.toNat = k.natAbs^2
    have hnn : 0 ≤ n.val := by omega
    have hnatAbs : n.val.toNat = k.natAbs * k.natAbs := by
      have hz : (n.val.toNat : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [Int.toNat_of_nonneg hnn, hk, ← Int.natAbs_mul_self]
        push_cast
        rfl
      exact_mod_cast hz
    have hsqNat : ∃ a, n.val.toNat = a * a := ⟨k.natAbs, hnatAbs⟩
    have hN1 : 1 ≤ n.val.toNat := by omega
    have := Aegis.BulbSwitch.sqrt_of_square n.val.toNat hN1 hsqNat
    rw [hr_eq, hrprev_eq, hmtoNat, this]
    push_cast
    ring
  · intro hsq
    have hN1 : 1 ≤ n.val.toNat := by omega
    have hnotNat : ¬ ∃ a, n.val.toNat = a * a := by
      rintro ⟨a, ha⟩
      apply hsq
      refine ⟨(a : ℤ), ?_⟩
      have : (n.val.toNat : ℤ) = (a : ℤ) * (a : ℤ) := by exact_mod_cast ha
      rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ n.val)] at this
      exact this
    have := Aegis.BulbSwitch.sqrt_of_not_square n.val.toNat hN1 hnotNat
    rw [hr_eq, hrprev_eq, hmtoNat, this]

theorem spec_10_neg :
    ¬ (∀ (n m r rprev : Std.I64) (hn : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hm : m.val = n.val - 1) (hr : bulb_switch n = ok r) (hrprev : bulb_switch m = ok rprev), (isSquare n.val → r.val = rprev.val + 1) ∧
      (¬ isSquare n.val → r.val = rprev.val)) := by
  sorry

end AegisSpec.BulbSwitch
