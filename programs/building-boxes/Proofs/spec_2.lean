import Aegis.MinimumBoxes.Code.Funs

/-
Proof of `spec_2` (building-boxes).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MinimumBoxes.minimum_boxes`

LeetCode problem `building-boxes`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.MinimumBoxes

namespace AegisSpec.MinimumBoxes

def tri (a : ℤ) : ℤ := a * (a + 1) / 2

def tetra (a : ℤ) : ℤ := a * (a + 1) * (a + 2) / 6

/-- `a*(a+1)` is always even. -/
theorem two_dvd_mul_succ (a : ℤ) : (2 : ℤ) ∣ a * (a + 1) := by
  have := Int.even_mul_succ_self a
  rcases this with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- `6` divides the product of three consecutive integers. -/
theorem six_dvd_mul (a : ℤ) : (6 : ℤ) ∣ a * (a + 1) * (a + 2) := by
  have h2 : (2 : ℤ) ∣ a * (a + 1) * (a + 2) :=
    Dvd.dvd.mul_right (two_dvd_mul_succ a) (a + 2)
  have h3 : (3 : ℤ) ∣ a * (a + 1) * (a + 2) := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℤ, (0 ≤ r ∧ r < 3) ∧ a = 3 * q + r :=
      ⟨a / 3, a % 3, ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
        by ring_nf; omega⟩
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with h | h | h <;> subst h
    · exact ⟨q * (3 * q + 1) * (3 * q + 2), by ring⟩
    · exact ⟨(3 * q + 1) * (3 * q + 2) * (q + 1), by ring⟩
    · exact ⟨(3 * q + 2) * (q + 1) * (3 * q + 4), by ring⟩
  have hcop : IsCoprime (2 : ℤ) 3 := by
    rw [Int.isCoprime_iff_gcd_eq_one]; decide
  have := hcop.mul_dvd h2 h3
  simpa using this

/-- Exact value of `tri`: there is `k` with `tri a = k` and `a*(a+1) = 2*k`. -/
theorem tri_spec (a : ℤ) : ∃ k : ℤ, tri a = k ∧ a * (a + 1) = 2 * k := by
  obtain ⟨k, hk⟩ := two_dvd_mul_succ a
  refine ⟨k, ?_, hk⟩
  unfold tri
  rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Exact value of `tetra`: there is `t` with `tetra a = t` and `a*(a+1)*(a+2) = 6*t`. -/
theorem tetra_spec (a : ℤ) : ∃ t : ℤ, tetra a = t ∧ a * (a + 1) * (a + 2) = 6 * t := by
  obtain ⟨t, ht⟩ := six_dvd_mul a
  refine ⟨t, ?_, ht⟩
  unfold tetra
  rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem tri_nonneg {a : ℤ} (ha : 0 ≤ a) : 0 ≤ tri a := by
  obtain ⟨k, hk, hkeq⟩ := tri_spec a
  rw [hk]
  nlinarith [hkeq]

theorem tetra_nonneg {a : ℤ} (ha : 0 ≤ a) : 0 ≤ tetra a := by
  obtain ⟨t, ht, hteq⟩ := tetra_spec a
  rw [ht]
  nlinarith [hteq, ha, mul_nonneg ha (by linarith : (0:ℤ) ≤ a + 1),
    mul_nonneg (mul_nonneg ha (by linarith : (0:ℤ) ≤ a + 1)) (by linarith : (0:ℤ) ≤ a + 2)]

/-- `tri (a+1) = tri a + (a+1)`. -/
theorem tri_succ (a : ℤ) : tri (a + 1) = tri a + (a + 1) := by
  obtain ⟨k, hk1, hkeq1⟩ := tri_spec a
  obtain ⟨k2, hk2, hkeq2⟩ := tri_spec (a + 1)
  have : k2 = k + (a + 1) := by nlinarith [hkeq1, hkeq2]
  rw [hk1, hk2, this]

/-- `tetra (a+1) = tetra a + tri (a+1)`. -/
theorem tetra_succ (a : ℤ) : tetra (a + 1) = tetra a + tri (a + 1) := by
  obtain ⟨t, ht1, hteq1⟩ := tetra_spec a
  obtain ⟨t2, ht2, hteq2⟩ := tetra_spec (a + 1)
  obtain ⟨k2, hk2, hkeq2⟩ := tri_spec (a + 1)
  have key : t2 = t + k2 := by nlinarith [hteq1, hteq2, hkeq2]
  rw [ht2, ht1, hk2]; exact key

theorem h_le_tri {a : ℤ} (ha : 1 ≤ a) : a ≤ tri a := by
  obtain ⟨k, hk, hkeq⟩ := tri_spec a
  rw [hk]
  nlinarith [hkeq]

def floorTri (m : ℤ) : ℤ :=
  if 0 ≤ m then ((Nat.findGreatest (fun a : ℕ => tri (a : ℤ) ≤ m) m.toNat : ℕ) : ℤ) else 0

def C (m : ℤ) : ℤ :=
  if m ≤ 0 then 0 else tetra (floorTri m) + tri (m - tri (floorTri m))

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def inRoom (n : ℤ) (p : Point) : Prop :=
  0 ≤ p.x ∧ p.x < n ∧ 0 ≤ p.y ∧ p.y < n ∧ 0 ≤ p.z ∧ p.z < n

def shiftBelow (p : Point) (dx dy : ℤ) : Point := ⟨p.x + dx, p.y + dy, p.z - 1⟩

def isNeighbourDir (dx dy : ℤ) : Prop :=
  (dx, dy) = (1, 0) ∨ (dx, dy) = (-1, 0) ∨ (dx, dy) = (0, 1) ∨ (dx, dy) = (0, -1)

def outsideHoriz (n : ℤ) (p : Point) (dx dy : ℤ) : Prop :=
  p.x + dx < 0 ∨ n ≤ p.x + dx ∨ p.y + dy < 0 ∨ n ≤ p.y + dy

def supported (n : ℤ) (P : Finset Point) : Prop :=
  ∀ p ∈ P, 1 ≤ p.z →
    (⟨p.x, p.y, p.z - 1⟩ : Point) ∈ P ∧
      ∀ dx dy : ℤ, isNeighbourDir dx dy →
        outsideHoriz n p dx dy ∨ shiftBelow p dx dy ∈ P

def validPlacement (n : ℤ) (P : Finset Point) : Prop :=
  P.card = n.toNat ∧ (∀ p ∈ P, inRoom n p) ∧ supported n P

def floorCount (P : Finset Point) : ℕ := (P.filter (fun p => p.z = 0)).card

/-- Let A be the largest integer a >= 1 such that a*(a+1)*(a+2)/6 <= n. Let R = n - A*(A+1)*(A+2)/6. Let F be the least integer f >= 0 such that f*(f+1)/2 >= R. The function returns a result r and r = A*(A+1)/2 + F.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_1 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000)
    (A F : ℤ)
    (hA_lo : 1 ≤ A)
    (hA_le : tetra A ≤ n.val)
    (hA_max : ∀ a : ℤ, 1 ≤ a → tetra a ≤ n.val → a ≤ A)
    (hF_lo : 0 ≤ F)
    (hF_ge : tri F ≥ n.val - tetra A)
    (hF_min : ∀ f : ℤ, 0 ≤ f → tri f ≥ n.val - tetra A → F ≤ f) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ r.val = tri A + F := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000)
    (A F : ℤ)
    (hA_lo : 1 ≤ A)
    (hA_le : tetra A ≤ n.val)
    (hA_max : ∀ a : ℤ, 1 ≤ a → tetra a ≤ n.val → a ≤ A)
    (hF_lo : 0 ≤ F)
    (hF_ge : tri F ≥ n.val - tetra A)
    (hF_min : ∀ f : ℤ, 0 ≤ f → tri f ≥ n.val - tetra A → F ≤ f), ∃ r : Std.I64, minimum_boxes n = ok r ∧ r.val = tri A + F) := by
  sorry

theorem ofIntCore_I64_val (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x ⟨h1, h2⟩).val = x :=
  IScalar.ofInt_val_eq ⟨h1, h2⟩

open Aeneas.Std in
-- Any tryMk on I64 with in-range value reduces to ok.
theorem tryMk_I64_ok (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    ∃ w : Std.I64, (Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x : Result Std.I64) = ok w := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore x ⟨h1, h2⟩, ?_⟩
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; apply decide_eq_true_iff.mpr; exact ⟨h1, h2⟩
  simp only [hb, dif_pos]
  rfl

open Aeneas.Std in
theorem sub_I64_exists (a b : Std.I64) (h1 : -2^63 ≤ a.val - b.val) (h2 : a.val - b.val < 2^63) :
    ∃ w : Std.I64, (a - b : Result Std.I64) = ok w := by
  obtain ⟨w, hw⟩ := tryMk_I64_ok (a.val - b.val) h1 h2
  exact ⟨w, by show Aeneas.Std.IScalar.sub a b = _; rw [Aeneas.Std.IScalar.sub]; exact hw⟩

open Aeneas.Std in
theorem add_I64_exists (a b : Std.I64) (h1 : -2^63 ≤ a.val + b.val) (h2 : a.val + b.val < 2^63) :
    ∃ w : Std.I64, (a + b : Result Std.I64) = ok w := by
  obtain ⟨w, hw⟩ := tryMk_I64_ok (a.val + b.val) h1 h2
  exact ⟨w, by show Aeneas.Std.IScalar.add a b = _; rw [Aeneas.Std.IScalar.add]; exact hw⟩

open Aeneas.Std in
theorem mul_I64_exists (a b : Std.I64) (h1 : -2^63 ≤ a.val * b.val) (h2 : a.val * b.val < 2^63) :
    ∃ w : Std.I64, (a * b : Result Std.I64) = ok w := by
  obtain ⟨w, hw⟩ := tryMk_I64_ok (a.val * b.val) h1 h2
  exact ⟨w, by show Aeneas.Std.IScalar.mul a b = _; rw [Aeneas.Std.IScalar.mul]; exact hw⟩

open Aeneas.Std in
theorem div_I64_exists (a : Std.I64) (ha : 0 ≤ a.val)
    (h1 : -2^63 ≤ a.val / 2) (h2 : a.val / 2 < 2^63) :
    ∃ w : Std.I64, (a / (2#i64) : Result Std.I64) = ok w := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val / 2) ⟨h1, h2⟩, ?_⟩
  show Aeneas.Std.IScalar.div a (2#i64) = _
  unfold Aeneas.Std.IScalar.div
  have hnoveflow : (decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide ((2#i64 : Std.I64).val = -1)) = false := by
    have h2 : ((2#i64 : Std.I64).val = -1) = False := by decide
    simp [h2]
  simp only [show ((2#i64 : Std.I64).val != 0) = true by decide, hnoveflow, if_true,
    show (¬ false = true) = True by decide, if_true]
  refine congrArg ok ?_
  apply congrArg
  -- goal: (div result).bv = (ofIntCore (a.val/2)).bv  (BitVec equality)
  rw [← BitVec.toInt_inj]
  show (a.bv.sdiv (2#i64).bv).toInt =
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val / 2) ⟨h1, h2⟩).bv.toInt
  rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv (2#i64).bv (Or.inr (by decide))]
  have ha2 : (a.bv).toInt = a.val := rfl
  have h2v : ((2#i64 : Std.I64).bv).toInt = 2 := by decide
  have hwv : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (a.val / 2) ⟨h1, h2⟩).bv.toInt = a.val / 2 := ofIntCore_I64_val (a.val / 2) h1 h2
  rw [ha2, h2v]
  have htdiv : a.val.tdiv 2 = a.val / 2 := Int.tdiv_eq_ediv_of_nonneg ha
  omega

open Aeneas.Std in
theorem sub_I64_val (a b : Std.I64) (h1 : -2^63 ≤ a.val - b.val) (h2 : a.val - b.val < 2^63) :
    ∃ w : Std.I64, (a - b : Result Std.I64) = ok w ∧ w.val = a.val - b.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val - b.val) ⟨h1, h2⟩, ?_,
    ofIntCore_I64_val (a.val - b.val) h1 h2⟩
  show Aeneas.Std.IScalar.sub a b = _
  rw [Aeneas.Std.IScalar.sub]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val - b.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; apply decide_eq_true_iff.mpr; exact ⟨h1, h2⟩
  simp only [hb, dif_pos]
  rfl

open Aeneas.Std in
theorem add_I64_val (a b : Std.I64) (h1 : -2^63 ≤ a.val + b.val) (h2 : a.val + b.val < 2^63) :
    ∃ w : Std.I64, (a + b : Result Std.I64) = ok w ∧ w.val = a.val + b.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val + b.val) ⟨h1, h2⟩, ?_,
    ofIntCore_I64_val (a.val + b.val) h1 h2⟩
  show Aeneas.Std.IScalar.add a b = _
  rw [Aeneas.Std.IScalar.add]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; apply decide_eq_true_iff.mpr; exact ⟨h1, h2⟩
  simp only [hb, dif_pos]
  rfl

open Aeneas.Std in
theorem mul_I64_val (a b : Std.I64) (h1 : -2^63 ≤ a.val * b.val) (h2 : a.val * b.val < 2^63) :
    ∃ w : Std.I64, (a * b : Result Std.I64) = ok w ∧ w.val = a.val * b.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val * b.val) ⟨h1, h2⟩, ?_,
    ofIntCore_I64_val (a.val * b.val) h1 h2⟩
  show Aeneas.Std.IScalar.mul a b = _
  rw [Aeneas.Std.IScalar.mul]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val * b.val) = true := by
    rw [Aeneas.Std.IScalar.check_bounds]; apply decide_eq_true_iff.mpr; exact ⟨h1, h2⟩
  simp only [hb, dif_pos]
  rfl

open Aeneas.Std in
theorem div_I64_val (a : Std.I64) (ha : 0 ≤ a.val)
    (h1 : -2^63 ≤ a.val / 2) (h2 : a.val / 2 < 2^63) :
    ∃ w : Std.I64, (a / (2#i64) : Result Std.I64) = ok w ∧ w.val = a.val / 2 := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val / 2) ⟨h1, h2⟩, ?_,
    ofIntCore_I64_val (a.val / 2) h1 h2⟩
  show Aeneas.Std.IScalar.div a (2#i64) = _
  unfold Aeneas.Std.IScalar.div
  have hnoveflow : (decide (a.val = Aeneas.Std.IScalar.min Aeneas.Std.IScalarTy.I64) &&
      decide ((2#i64 : Std.I64).val = -1)) = false := by
    have h2' : ((2#i64 : Std.I64).val = -1) = False := by decide
    simp [h2']
  simp only [show ((2#i64 : Std.I64).val != 0) = true by decide, hnoveflow, if_true,
    show (¬ false = true) = True by decide, if_true]
  refine congrArg ok ?_
  apply congrArg
  rw [← BitVec.toInt_inj]
  show (a.bv.sdiv (2#i64).bv).toInt =
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) (a.val / 2) ⟨h1, h2⟩).bv.toInt
  rw [BitVec.toInt_sdiv_of_ne_or_ne a.bv (2#i64).bv (Or.inr (by decide))]
  have ha2 : (a.bv).toInt = a.val := rfl
  have h2v : ((2#i64 : Std.I64).bv).toInt = 2 := by decide
  have hwv : (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
      (a.val / 2) ⟨h1, h2⟩).bv.toInt = a.val / 2 := ofIntCore_I64_val (a.val / 2) h1 h2
  rw [ha2, h2v]
  have htdiv : a.val.tdiv 2 = a.val / 2 := Int.tdiv_eq_ediv_of_nonneg ha
  omega

set_option maxHeartbeats 1000000 in
/-- Loop 0 always returns `ok`. The invariant carried through the induction:
    `remaining.val + tetra(h.val-1) = n.val`, `ans.val = tri(h.val-1)`,
    `layer.val = tri(h.val)`, `1 ≤ h.val`, with `0 ≤ remaining.val`. -/
theorem loop0_total (n : Std.I64) (hn_hi : n.val ≤ 1000000000) :
    ∀ (m : ℕ) (remaining ans h layer : Std.I64),
      1 ≤ h.val → remaining.toNat = m →
      remaining.val + tetra (h.val - 1) = n.val →
      ans.val = tri (h.val - 1) →
      layer.val = tri h.val →
      0 ≤ remaining.val →
      ∃ rf af : Std.I64, minimum_boxes_loop0 remaining ans h layer = ok (rf, af) ∧
        0 ≤ af.val ∧ af.val ≤ n.val ∧ 0 ≤ rf.val ∧ rf.val ≤ n.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro remaining ans h layer hh1 hm hinv_an hinv_la hinv_re hrem
    have h1val : (1#i64 : Std.I64).val = 1 := by decide
    have h2val : (2#i64 : Std.I64).val = 2 := by decide
    rw [minimum_boxes_loop0]
    unfold loop minimum_boxes_loop0.body
    rcases lt_or_ge remaining layer with hlt | hge
    · -- remaining < layer: done branch
      refine ⟨remaining, ans, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [if_neg (not_le.mpr hlt)]
        simp
      · rw [hinv_la]; exact tri_nonneg (by omega)
      · have hle : tri (h.val - 1) ≤ tetra (h.val - 1) := by
          obtain ⟨t, ht1, hteq1⟩ := tetra_spec (h.val - 1)
          obtain ⟨k, hk1, hkeq1⟩ := tri_spec (h.val - 1)
          rw [ht1, hk1]
          set a : ℤ := h.val - 1 with ha
          have ha0 : 0 ≤ a := by omega
          nlinarith [hteq1, hkeq1, ha0, mul_nonneg ha0 (by linarith : (0:ℤ) ≤ a + 1),
            mul_nonneg (mul_nonneg ha0 (by linarith : (0:ℤ) ≤ a + 1)) (by linarith : (0:ℤ) ≤ a + 2)]
        nlinarith [hinv_an, hinv_la, tetra_nonneg (show (0:ℤ) ≤ h.val - 1 by omega), hle]
      · exact hrem
      · nlinarith [hinv_an, tetra_nonneg (show (0:ℤ) ≤ h.val - 1 by omega)]
    · -- remaining >= layer: continue
      -- Entry bounds.
      have htetra_nonneg : 0 ≤ tetra (h.val - 1) := tetra_nonneg (by omega)
      have htri_h : 0 ≤ tri h.val := tri_nonneg (by omega)
      have htri_h1 : 1 ≤ tri h.val := by
        have := h_le_tri (a := h.val) hh1
        -- need tri h.val ≥ 1; h.val ≥ 1 so tri h.val = h.val*(h.val+1)/2 ≥ 1
        obtain ⟨k, hk, hkeq⟩ := tri_spec h.val
        rw [hk]; nlinarith [hkeq, hh1]
      have hge_v : layer.val ≤ remaining.val := hge
      have hrem_le : remaining.val ≤ n.val := by nlinarith [hinv_re, htetra_nonneg]
      have hlayer_eq : layer.val = tri h.val := hinv_re
      have hlayer_nonneg : 0 ≤ layer.val := by rw [hlayer_eq]; exact tri_nonneg (by omega)
      have hlayer_n : layer.val ≤ n.val := by rw [hlayer_eq]; nlinarith [hge_v, hrem_le]
      have han_le : ans.val ≤ n.val := by
        have hle : tri (h.val - 1) ≤ tetra (h.val - 1) := by
          obtain ⟨t, ht1, hteq1⟩ := tetra_spec (h.val - 1)
          obtain ⟨k, hk1, hkeq1⟩ := tri_spec (h.val - 1)
          rw [ht1, hk1]; nlinarith [hteq1, hkeq1]
        nlinarith [hinv_an, hinv_la, htetra_nonneg, hle]
      have hh_le : h.val ≤ n.val := by
        have h1 := h_le_tri (a := h.val) hh1
        nlinarith [h1, hlayer_eq, hge_v, hrem_le]
      have htri_h1_nonneg : 0 ≤ tri (h.val - 1) := tri_nonneg (by omega)
      -- The operations, in reduction order, each with its value.
      obtain ⟨wr, hwr_eq, hwr_val⟩ := sub_I64_val remaining layer
        (by nlinarith [hrem_le, hlayer_n, hn_hi, hlayer_nonneg])
        (by nlinarith [hrem_le, hlayer_n, hn_hi, hlayer_nonneg])
      obtain ⟨wa, hwa_eq, hwa_val⟩ := add_I64_val ans h
        (by nlinarith [hinv_la, htri_h1_nonneg, han_le, hh_le, hn_hi])
        (by nlinarith [hinv_la, htri_h1_nonneg, han_le, hh_le, hn_hi])
      obtain ⟨wh, hwh_eq, hwh_val⟩ := add_I64_val h (1#i64)
        (by rw [h1val]; omega) (by rw [h1val]; omega)
      obtain ⟨wi, hwi_eq, hwi_val⟩ := add_I64_val wh (1#i64)
        (by rw [h1val]; omega) (by rw [h1val]; omega)
      obtain ⟨wi1, hwi1_eq, hwi1_val⟩ := mul_I64_val wh wi
        (by nlinarith [hwh_val, hwi_val, hh_le, hn_hi, h1val])
        (by nlinarith [hwh_val, hwi_val, hh_le, hn_hi, h1val])
      -- Value facts in ℤ.
      have hwh_v : wh.val = h.val + 1 := by rw [hwh_val, h1val]
      have hwi_v : wi.val = h.val + 2 := by rw [hwi_val, hwh_v, h1val]; omega
      have hwi1_v : wi1.val = (h.val + 1) * (h.val + 2) := by
        rw [hwi1_val, hwh_v, hwi_v]
      -- Product bound.
      have hprod_lt : wi1.val < 2 ^ 63 := by
        rw [hwi1_v]; nlinarith [hh_le, hn_hi]
      have hprod_nonneg : 0 ≤ wi1.val := by rw [hwi1_v]; positivity
      obtain ⟨wla, hwla_eq, hwla_val⟩ := div_I64_val wi1
        hprod_nonneg
        (by omega)
        (by omega)
      -- New invariant equalities.
      have hinv_an' : wr.val + tetra (wh.val - 1) = n.val := by
        rw [hwr_val, hwh_v]
        -- wr.val = remaining.val - layer.val = remaining.val - tri h.val
        have hlayer_tri : layer.val = tri h.val := hlayer_eq
        rw [hlayer_tri]
        -- goal: remaining.val - tri h.val + tetra ((h.val+1) - 1) = n.val
        have hts : tetra h.val = tetra (h.val - 1) + tri h.val := by
          have := tetra_succ (h.val - 1)
          have he : h.val - 1 + 1 = h.val := by omega
          rw [he] at this; exact this
        have h3 : (h.val + 1) - 1 = h.val := by omega
        rw [h3]; omega
      have hinv_la' : wa.val = tri (wh.val - 1) := by
        rw [hwa_val, hwh_v]
        have hts : tri h.val = tri (h.val - 1) + h.val := by
          have := tri_succ (h.val - 1)
          have he : h.val - 1 + 1 = h.val := by omega
          rw [he] at this; linarith [this]
        have h3 : (h.val + 1) - 1 = h.val := by omega
        rw [h3]; omega
      have hinv_re' : wla.val = tri wh.val := by
        rw [hwla_val, hwi1_v, hwh_v]
        -- (h.val+1)*(h.val+2)/2 = tri (h.val+1)
        unfold tri
        ring_nf
      have hrem_nonneg : 0 ≤ wr.val := by rw [hwr_val, hlayer_eq]; omega
      have hh1_nonneg : 1 ≤ wh.val := by rw [hwh_v]; omega
      -- Measure decreases.
      have hmeasure : wr.toNat < m := by
        have hwr_lt : wr.val < remaining.val := by
          rw [hwr_val, hlayer_eq]; omega
        have hpos : 0 < remaining.val := by omega
        have : wr.toNat < remaining.toNat := by
          rw [Int.toNat_lt_toNat hpos]; exact hwr_lt
        rw [hm] at this; exact this
      -- Apply IH to the new state.
      obtain ⟨rf, af, hr, _han_lo, _han_hi, _hrem', _hrn⟩ := ih wr.toNat hmeasure wr wa wh wla hh1_nonneg rfl
        hinv_an' hinv_la' hinv_re' hrem_nonneg
      refine ⟨rf, af, ?_, ?_, ?_, ?_, ?_⟩
      · -- Reduce the unfolded body to `minimum_boxes_loop0 wr wa wh wla`.
        have hcond : remaining ≥ layer := hge
        simp only [ge_iff_le, if_pos hcond, hwr_eq, hwa_eq, hwh_eq,
          hwi_eq, hwi1_eq, hwla_eq, bind_ok]
        exact hr
      · exact _han_lo
      · exact _han_hi
      · exact _hrem'
      · exact _hrn

set_option maxHeartbeats 1000000 in
/-- Loop 1 always returns `ok`. The invariant carried through the induction:
    the conserved quantity `remaining.val + tri(i.val-1) = n.val`, together with
    the scalar `ans.val + remaining.val = base.val + n.val` that keeps `ans`
    bounded by `base.val + n.val`, plus `0 ≤ ans.val` and `1 ≤ i.val`.  The
    starting value of `ans` is captured by `base` (equal to `ans` at `i = 1`). -/
theorem loop1_total (n base : Std.I64) (hn_hi : n.val ≤ 1000000000)
    (hbn : base.val + n.val < 2 ^ 63) :
    ∀ (m : ℕ) (remaining ans i : Std.I64),
      1 ≤ i.val → remaining.toNat = m →
      remaining.val + tri (i.val - 1) = n.val →
      ans.val + remaining.val ≤ base.val + n.val →
      0 ≤ ans.val → ans.val ≤ base.val + n.val →
      ∃ r : Std.I64, minimum_boxes_loop1 remaining ans i = ok r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro remaining ans i hi hm hinv_an hinv_base han_lo han_hi
    have h1val : (1#i64 : Std.I64).val = 1 := by decide
    rw [minimum_boxes_loop1]
    unfold loop minimum_boxes_loop1.body
    rcases lt_or_ge (0#i64) remaining with hlt | hge
    · -- remaining > 0: continue
      -- Entry bounds.
      have hrem_pos : 0 < remaining.val := hlt
      have htri_i : 0 ≤ tri i.val := tri_nonneg (by omega)
      have htri_i1 : 0 ≤ tri (i.val - 1) := tri_nonneg (by omega)
      have h0val : (0#i64 : Std.I64).val = 0 := by decide
      have htri_ge : i.val - 1 ≤ tri (i.val - 1) := by
        obtain ⟨k, hk, hkeq⟩ := tri_spec (i.val - 1)
        rw [hk]; nlinarith [hkeq, hi]
      have hrem_n : remaining.val ≤ n.val := by nlinarith [hinv_an, htri_i1]
      have hi_n : i.val ≤ n.val := by nlinarith [hinv_an, htri_ge, hrem_pos]
      -- Operations, in reduction order.
      obtain ⟨wr, hwr_eq, hwr_val⟩ := sub_I64_val remaining i
        (by nlinarith [hrem_n, hi_n, hn_hi]) (by nlinarith [hrem_n, hi_n, hn_hi])
      obtain ⟨wa, hwa_eq, hwa_val⟩ := add_I64_val ans (1#i64)
        (by rw [h1val]; omega) (by rw [h1val]; nlinarith [han_hi, hbn])
      obtain ⟨wi, hwi_eq, hwi_val⟩ := add_I64_val i (1#i64)
        (by rw [h1val]; nlinarith [hi_n, hn_hi]) (by rw [h1val]; nlinarith [hi_n, hn_hi])
      have hwi_v : wi.val = i.val + 1 := by rw [hwi_val, h1val]
      have hinv_an' : wr.val + tri (wi.val - 1) = n.val := by
        rw [hwr_val, hwi_v]
        have hts : tri i.val = tri (i.val - 1) + i.val := by
          have := tri_succ (i.val - 1)
          have he : i.val - 1 + 1 = i.val := by omega
          rw [he] at this; linarith [this]
        have h3 : (i.val + 1) - 1 = i.val := by omega
        rw [h3]; omega
      have hi1_nonneg : 1 ≤ wi.val := by rw [hwi_v]; omega
      -- Measure decreases.
      have hmeasure : wr.toNat < m := by
        have hwr_lt : wr.val < remaining.val := by rw [hwr_val]; omega
        have hpos : 0 < remaining.val := by omega
        have : wr.toNat < remaining.toNat := by
          rw [Int.toNat_lt_toNat hpos]; exact hwr_lt
        rw [hm] at this; exact this
      have han_lo' : 0 ≤ wa.val := by rw [hwa_val]; omega
      have han_base' : wa.val + wr.val ≤ base.val + n.val := by
        rw [hwa_val, hwr_val, h1val]; nlinarith [hinv_base, hi]
      have han_hi' : wa.val ≤ base.val + n.val := by
        rw [hwa_val]; nlinarith [hinv_base, hrem_pos]
      obtain ⟨r, hr⟩ := ih wr.toNat hmeasure wr wa wi hi1_nonneg rfl hinv_an' han_base' han_lo' han_hi'
      refine ⟨r, ?_⟩
      have hcond : remaining > 0#i64 := hlt
      simp only [gt_iff_lt, if_pos hcond, hwr_eq, hwa_eq, hwi_eq, bind_ok]
      exact hr
    · -- remaining ≤ 0: done branch
      refine ⟨ans, ?_⟩
      dsimp only
      rw [if_neg (not_lt.mpr hge)]
      simp

theorem spec_2 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r := by
  have h1val : (1#i64 : Std.I64).val = 1 := by decide
  have h2val : (2#i64 : Std.I64).val = 2 := by decide
  have h0val : (0#i64 : Std.I64).val = 0 := by decide
  have htetra0 : tetra (0 : ℤ) = 0 := by unfold tetra; norm_num
  have htri0 : tri (0 : ℤ) = 0 := by unfold tri; norm_num
  -- `1 + 1 = 2` on I64.
  obtain ⟨i2, hi2_eq, hi2_val⟩ := add_I64_val (1#i64) (1#i64)
    (by rw [h1val]; omega) (by rw [h1val]; omega)
  -- `1 * 2 = 2`.
  obtain ⟨i1, hi1_eq, hi1_val⟩ := mul_I64_val (1#i64) i2
    (by rw [h1val, hi2_val]; omega) (by rw [h1val, hi2_val]; omega)
  -- `i1.val = 2`.
  have hi1_two : i1.val = 2 := by rw [hi1_val, hi2_val, h1val]; omega
  -- `2 / 2 = 1`.
  obtain ⟨layer, hlayer_eq, hlayer_val⟩ := div_I64_val i1
    (by omega) (by omega) (by omega)
  -- layer.val = 1.
  have hlayer1 : layer.val = 1 := by rw [hlayer_val, hi1_two]; norm_num
  -- `tri 1 = 1`.
  have htri1 : tri (1 : ℤ) = 1 := by unfold tri; norm_num
  -- Apply loop0 to the initial state (remaining = n, ans = 0, h = 1, layer = 1).
  obtain ⟨rf, af, hloop0, haf_lo, haf_hi, hrf_lo, hrf_hi⟩ :=
    loop0_total n hn_hi n.val.toNat n 0#i64 1#i64 layer
    (by rw [h1val]) rfl
    (by rw [h1val]; norm_num [tetra])
    (by rw [h0val, h1val]; norm_num [tri])
    (by rw [hlayer1, h1val]; norm_num [tri])
    (by omega)
  -- `0 ≤ rf.val` and `rf.val ≤ n.val`, supplied by loop0.
  -- `af.val ≤ n.val ≤ 10^9` and `rf.val ≤ n.val ≤ 10^9`, so their sum is in range.
  have hbn : af.val + rf.val < 2 ^ 63 := by nlinarith [haf_hi, hrf_hi, hn_hi]
  -- Apply loop1 to the resulting state, with conserved quantity `rf.val`.
  obtain ⟨r, hr⟩ := loop1_total rf af (by omega) hbn rf.val.toNat rf af 1#i64
    (by rw [h1val]) rfl
    (by rw [h1val]; norm_num [tri])
    (le_refl _)
    haf_lo (by omega)
  refine ⟨r, ?_⟩
  -- Reduce `minimum_boxes n` down to `loop1 rf af 1`.
  rw [minimum_boxes]
  simp only [hi2_eq, hi1_eq, hlayer_eq, hloop0, bind_ok]
  -- Now goal should be `minimum_boxes_loop1 rf af 1 = ok r`.
  exact hr

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r) := by
  sorry

/-- The function returns r and 1 <= r <= n.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_3 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ 1 ≤ r.val ∧ r.val ≤ n.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧ 1 ≤ r.val ∧ r.val ≤ n.val) := by
  sorry

/-- Define C(0) = 0. For m >= 1, let a be the largest integer with a*(a+1)/2 <= m, let e = m - a*(a+1)/2, and define C(m) = a*(a+1)*(a+2)/6 + e*(e+1)/2. The function returns r and n <= C(r).
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_4 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ n.val ≤ C r.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧ n.val ≤ C r.val) := by
  sorry

/-- Define C(0) = 0. For m >= 1, let a be the largest integer with a*(a+1)/2 <= m, let e = m - a*(a+1)/2, and define C(m) = a*(a+1)*(a+2)/6 + e*(e+1)/2. The function returns r and C(r-1) < n.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_5 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ C (r.val - 1) < n.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧ C (r.val - 1) < n.val) := by
  sorry

/-- The function returns r. Consider every valid placement P: a set of n integer triples (x,y,z) with 0 <= x,y,z < n such that for every (x,y,z) in P with z > 0, the triple (x,y,z-1) is in P, and for each (dx,dy) in {(1,0),(-1,0),(0,1),(0,-1)}, either (x+dx,y+dy,z-1) lies outside the room (x+dx < 0 or x+dx >= n or y+dy < 0 or y+dy >= n) or (x+dx,y+dy,z-1) is in P. For every such P, the number of triples in P with z=0 is at least r.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_6 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧
      ∀ P : Finset Point, validPlacement n.val P → r.val ≤ (floorCount P : ℤ) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧
      ∀ P : Finset Point, validPlacement n.val P → r.val ≤ (floorCount P : ℤ)) := by
  sorry

/-- The function returns r. There exists a valid placement P, defined as a set of n integer triples (x,y,z) with 0 <= x,y,z < n such that for every (x,y,z) in P with z > 0, the triple (x,y,z-1) is in P, and for each (dx,dy) in {(1,0),(-1,0),(0,1),(0,-1)}, either (x+dx,y+dy,z-1) lies outside the room or (x+dx,y+dy,z-1) is in P, such that exactly r triples in P have z=0.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_7 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧
      ∃ P : Finset Point, validPlacement n.val P ∧ (floorCount P : ℤ) = r.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧
      ∃ P : Finset Point, validPlacement n.val P ∧ (floorCount P : ℤ) = r.val) := by
  sorry

/-- Let r1 = minimum_boxes(n1) and r2 = minimum_boxes(n2). Both calls return results and r1 <= r2.
  Preconditions: n1 and n2 are integers with 1 <= n1 <= n2 <= 1000000000. -/
theorem spec_8 (n1 n2 : Std.I64) (h1_lo : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2_hi : n2.val ≤ 1000000000) :
    ∃ r1 r2 : Std.I64,
      minimum_boxes n1 = ok r1 ∧ minimum_boxes n2 = ok r2 ∧ r1.val ≤ r2.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n1 n2 : Std.I64) (h1_lo : 1 ≤ n1.val) (h12 : n1.val ≤ n2.val)
    (h2_hi : n2.val ≤ 1000000000), ∃ r1 r2 : Std.I64,
      minimum_boxes n1 = ok r1 ∧ minimum_boxes n2 = ok r2 ∧ r1.val ≤ r2.val) := by
  sorry

/-- Let r = minimum_boxes(n) and r' = minimum_boxes(n+1). Both calls return results and r <= r' <= r+1.
  Preconditions: n is an integer with 1 <= n < 1000000000. -/
theorem spec_9 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val < 1000000000) :
    ∃ nm r r' : Std.I64,
      (n + 1#i64 : Result Std.I64) = ok nm ∧
        minimum_boxes n = ok r ∧ minimum_boxes nm = ok r' ∧
          r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val < 1000000000), ∃ nm r r' : Std.I64,
      (n + 1#i64 : Result Std.I64) = ok nm ∧
        minimum_boxes n = ok r ∧ minimum_boxes nm = ok r' ∧
          r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- The function returns r and r = 1 if and only if n = 1.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_10 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ (r.val = 1 ↔ n.val = 1) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧ (r.val = 1 ↔ n.val = 1)) := by
  sorry

/-- Let A be the largest integer a >= 1 such that a*(a+1)*(a+2)/6 <= n. The function returns r and A*(A+1)/2 <= r <= (A+1)*(A+2)/2.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_11 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000)
    (A : ℤ)
    (hA_lo : 1 ≤ A)
    (hA_le : tetra A ≤ n.val)
    (hA_max : ∀ a : ℤ, 1 ≤ a → tetra a ≤ n.val → a ≤ A) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ tri A ≤ r.val ∧ r.val ≤ tri (A + 1) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000)
    (A : ℤ)
    (hA_lo : 1 ≤ A)
    (hA_le : tetra A ≤ n.val)
    (hA_max : ∀ a : ℤ, 1 ≤ a → tetra a ≤ n.val → a ≤ A), ∃ r : Std.I64, minimum_boxes n = ok r ∧ tri A ≤ r.val ∧ r.val ≤ tri (A + 1)) := by
  sorry

/-- The function returns r and r <= 1650467.
  Preconditions: n is an integer with 1 <= n <= 1000000000. -/
theorem spec_12 (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000) :
    ∃ r : Std.I64, minimum_boxes n = ok r ∧ r.val ≤ 1650467 := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 1000000000), ∃ r : Std.I64, minimum_boxes n = ok r ∧ r.val ≤ 1650467) := by
  sorry

end AegisSpec.MinimumBoxes
