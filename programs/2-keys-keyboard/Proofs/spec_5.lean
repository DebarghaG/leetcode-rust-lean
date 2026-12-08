import Aegis.MinSteps.Code.Funs

/-
Proof of `spec_5` (2-keys-keyboard).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinSteps.Helpers

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.MinSteps

namespace Aegis.MinSteps

def loopCont {α β : Type} (body : α → Result (ControlFlow α β)) :
    ControlFlow α β → Result β := fun r => match r with
      | cont y => loop body y
      | done y => ok y

/-- One unfolding step of `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = (body x) >>= loopCont body := by
  unfold Aeneas.Std.loop
  rfl

/-- `tryMk` yields `ok` when the value is in range. -/
theorem tryMk_ok_of_bounds {x : ℤ}
    (h : -2 ^ (64 - 1) ≤ x ∧ x < 2 ^ (64 - 1)) :
    IScalar.tryMk IScalarTy.I64 x = ok (IScalar.ofIntCore x (by exact h)) := by
  have hb : IScalar.check_bounds IScalarTy.I64 x = true := by
    simp only [IScalar.check_bounds, decide_eq_true_eq]
    exact h
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [hb, dite_eq_left, ofOption]

/-- Inner extraction: repeatedly divide `m` by `d` while `d ∣ m`, accumulating `d` per
division in `ans`. Fuel bounds the number of divisions (bounded by `m.toNat`). -/
def innerExtract (fuel : ℕ) (m ans d : ℤ) : ℤ × ℤ :=
  match fuel with
  | 0 => (m, ans)
  | fuel+1 => if d ∣ m then innerExtract fuel (m / d) (ans + d) d else (m, ans)

/-- Reduction of `m % d` for `d ≠ 0`, with its value. -/
theorem mod_ok (m d : Std.I64) (hd : d.val ≠ 0) :
    ∃ x : Std.I64, (m % d : Result Std.I64) = ok x ∧ x.val = m.val.tmod d.val := by
  refine ⟨⟨m.bv.srem d.bv⟩, ?_, ?_⟩
  · show IScalar.rem m d = _
    unfold IScalar.rem
    rw [if_pos (by simpa using hd)]
  · show (m.bv.srem d.bv).toInt = m.val.tmod d.val
    rw [show m.val = m.bv.toInt from rfl, show d.val = d.bv.toInt from rfl]
    exact BitVec.toInt_srem m.bv d.bv

/-- Reduction of `m / d` for `d > 0`, with its value. -/
theorem div_ok (m d : Std.I64) (hm : 0 < m.val) (hd : 0 < d.val) :
    ∃ x : Std.I64, (m / d : Result Std.I64) = ok x ∧ x.val = m.val / d.val := by
  refine ⟨⟨m.bv.sdiv d.bv⟩, ?_, ?_⟩
  · show IScalar.div m d = _
    unfold IScalar.div
    have hd0 : d.val ≠ 0 := ne_of_gt hd
    rw [if_pos (by simpa using hd0), if_pos]
    intro hcon
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hcon
    obtain ⟨_, h2⟩ := hcon
    omega
  · show (m.bv.sdiv d.bv).toInt = m.val / d.val
    have hmne : m.bv ≠ BitVec.intMin 64 := by
      intro hmin
      have hval : m.val = (BitVec.intMin 64 : BitVec 64).toInt := by
        rw [show m.val = m.bv.toInt from rfl, hmin]
      have : (BitVec.intMin 64 : BitVec 64).toInt = -2 ^ (64 - 1) := by
        simp [BitVec.intMin]
      omega
    have hne : m.bv ≠ BitVec.intMin 64 ∨ d.bv ≠ (-1 : BitVec 64) := Or.inl hmne
    rw [show m.val = m.bv.toInt from rfl, show d.val = d.bv.toInt from rfl]
    rw [BitVec.toInt_sdiv_of_ne_or_ne m.bv d.bv hne]
    exact Int.tdiv_eq_ediv_of_nonneg (le_of_lt hm)

/-- The value of `ofIntCore x h` is `x`, for in-range `x`. -/
theorem val_ofIntCore (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧
    x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x h).val = x := by
  show (IScalar.ofIntCore (ty := IScalarTy.I64) x h).bv.toInt = x
  unfold IScalar.ofIntCore Aeneas.Std.IScalar.bv
  simp only []
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  have hNpos : (0:ℤ) < 2 ^ IScalarTy.I64.numBits := by positivity
  have hNne : (2:ℤ) ^ IScalarTy.I64.numBits ≠ 0 := ne_of_gt hNpos
  have hb2 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by rw [hnum]
  have hlo : -2 ^ 63 ≤ x := by have := h.1; rw [hb2] at this; exact this
  have hhi : x < 2 ^ 63 := by have := h.2; rw [hb2] at this; exact this
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * (x % 2 ^ IScalarTy.I64.numBits).toNat < 2 ^ IScalarTy.I64.numBits then
        ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ)
      else ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) - 2 ^ IScalarTy.I64.numBits) = x
  have hr0 : (0:ℤ) ≤ x % 2 ^ IScalarTy.I64.numBits := Int.emod_nonneg x hNne
  have hr1 : x % 2 ^ IScalarTy.I64.numBits < 2 ^ IScalarTy.I64.numBits := Int.emod_lt_of_pos x hNpos
  have hkn : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x % 2 ^ IScalarTy.I64.numBits :=
    Int.toNat_of_nonneg hr0
  have hN64 : (2:ℤ) ^ IScalarTy.I64.numBits = 2 ^ 64 := rfl
  have hb1 : (2:ℤ) ^ 63 ≤ 2 ^ IScalarTy.I64.numBits := by rw [hN64]; norm_num
  have hxmod : x % 2 ^ IScalarTy.I64.numBits = x ∨
      x % 2 ^ IScalarTy.I64.numBits = x + 2 ^ IScalarTy.I64.numBits := by
    rcases le_or_gt 0 x with hxpos | hxneg
    · left; exact Int.emod_eq_of_lt hxpos (by omega)
    · right
      have hdiv : x / 2 ^ IScalarTy.I64.numBits = -1 :=
        Int.ediv_eq_neg_one_of_neg_of_le hxneg (by omega)
      have hrel := Int.emod_add_ediv_mul x (2 ^ IScalarTy.I64.numBits)
      rw [hdiv] at hrel; omega
  rcases le_or_gt 0 x with hxpos | hxneg
  · rw [if_pos]
    · omega
    · have hkx : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x := by
        rw [hkn]; rcases hxmod with hm | hm
        · exact hm
        · exfalso; omega
      have hcast : (2 * (x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) < 2 ^ IScalarTy.I64.numBits := by
        push_cast; rw [hkx, hN64]; omega
      exact_mod_cast hcast
  · rw [if_neg]
    · have hkx : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x + 2 ^ IScalarTy.I64.numBits := by
        rw [hkn]; rcases hxmod with hm | hm
        · exfalso; omega
        · exact hm
      rw [hkx, hN64]; omega
    · have hkx : ((x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) = x + 2 ^ IScalarTy.I64.numBits := by
        rw [hkn]; rcases hxmod with hm | hm
        · exfalso; omega
        · exact hm
      have hcast : ¬ (2 * (x % 2 ^ IScalarTy.I64.numBits).toNat : ℤ) < 2 ^ IScalarTy.I64.numBits := by
        rw [hkx, hN64]; omega
      intro hlt
      apply hcast
      exact_mod_cast hlt

theorem add_ok (a b : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
         a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ x : Std.I64, (a + b : Result Std.I64) = ok x ∧ x.val = a.val + b.val := by
  refine ⟨IScalar.ofIntCore (a.val + b.val) h, ?_, ?_⟩
  · show IScalar.add a b = _
    unfold IScalar.add
    exact tryMk_ok_of_bounds h
  · exact val_ofIntCore _ h

-- unfold inner loop one step
theorem inner_loop_step (m ans d : Std.I64) :
    min_steps_loop0_loop0 m ans d =
      (min_steps_loop0_loop0.body d m ans) >>= loopCont
        (fun (m1, ans1) => min_steps_loop0_loop0.body d m1 ans1) := by
  unfold min_steps_loop0_loop0
  exact loop_step _ _

/-- Reduction of the inner loop body when `d ∣ m`. -/
theorem body_cont (d m ans p1 p2 : Std.I64)
    (hp1 : (m / d : Result Std.I64) = ok p1)
    (hp2 : (ans + d : Result Std.I64) = ok p2)
    (hi : (m % d : Result Std.I64) = ok (0#i64)) :
    min_steps_loop0_loop0.body d m ans = ok (ControlFlow.cont (p1, p2)) := by
  unfold min_steps_loop0_loop0.body
  rw [hi, bind_ok, if_pos rfl, hp2, bind_ok, hp1, bind_ok]

/-- Reduction of the inner loop body when `¬ d ∣ m`. -/
theorem body_done (d m ans i : Std.I64)
    (himod : (m % d : Result Std.I64) = ok i)
    (hne : i ≠ (0#i64)) :
    min_steps_loop0_loop0.body d m ans = ok (ControlFlow.done (m, ans)) := by
  unfold min_steps_loop0_loop0.body
  rw [himod, bind_ok, if_neg]
  intro hcon
  exact hne (by rw [hcon])

/-- When the running value is `1`, no more divisions happen (provided `d ∤ 1`). -/
theorem innerExtract_one (fuel : ℕ) (b d : ℤ) (h : ¬ d ∣ 1) :
    innerExtract fuel 1 b d = (1, b) := by
  cases fuel with
  | zero => rfl
  | succ g => unfold innerExtract; rw [if_neg h]

/-- Characterization of the inner loop: it divides out all factors of `d` from `m`,
adding `d` to `ans` each time, up to `fuel` divisions. -/
theorem inner_char : ∀ (n : ℕ) (m ans d : Std.I64),
    m.val.toNat = n → 1 ≤ m.val → 2 ≤ d.val → 0 ≤ ans.val →
    ans.val + m.val < 2 ^ 63 → ∀ fuel, m.val.toNat ≤ fuel →
    ∃ p : Std.I64 × Std.I64, min_steps_loop0_loop0 m ans d = ok p ∧
      p.1.val = (innerExtract fuel m.val ans.val d.val).1 ∧
      p.2.val = (innerExtract fuel m.val ans.val d.val).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro m ans d hmn hm1 hd2 hans0 hbound fuel hfuel
    rw [inner_loop_step]
    by_cases hdvd : d.val ∣ m.val
    · -- divide case
      have hdle : d.val ≤ m.val := Int.le_of_dvd (by omega) hdvd
      obtain ⟨p1, hp1, hv1⟩ := div_ok m d (by omega) (by omega)
      obtain ⟨p2, hp2, hv2⟩ := add_ok ans d (by
        constructor
        · rw [show (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 from rfl]; omega
        · rw [show (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 from rfl]; omega)
      have hi : (m % d : Result Std.I64) = ok (0#i64) := by
        obtain ⟨i, hi, hiv⟩ := mod_ok m d (by omega)
        have hz : m.val.tmod d.val = 0 := Int.tmod_eq_zero_of_dvd hdvd
        have hi0 : i.val = 0 := by rw [hiv, hz]
        have hij : i = (0#i64) := by
          apply IScalar.val_eq_imp; rw [hi0]; rfl
        rw [hi, hij]
      rw [body_cont d m ans p1 p2 hp1 hp2 hi, bind_tc_ok]
      by_cases hp1one : p1.val = 1
      · -- m = d: terminates next iteration; result (p1, p2)
        have hmd : m.val = d.val := by
          obtain ⟨c, hc⟩ := hdvd
          have heq : m.val / d.val = c := by rw [hc, Int.mul_ediv_cancel_left c (by omega)]
          have h1 : p1.val = m.val / d.val := hv1
          rw [heq] at h1; rw [hp1one] at h1   -- h1 : 1 = c
          rw [hc, ← h1]; ring
        -- compute loop on (p1, p2) = (1, ans+d)
        have hd1 : ¬ (d.val ∣ (1:ℤ)) := by
          intro hcon; have := Int.le_of_dvd (by norm_num) hcon; omega
        -- p1 % d = ok (val 1)
        obtain ⟨j, hj, hjv⟩ := mod_ok p1 d (by omega)
        have hjval : j.val = 1 := by
          rw [hjv, hp1one]; show (1:ℤ).tmod d.val = 1
          rw [Int.tmod_eq_of_lt (by norm_num) (by omega)]
        have hjne : j ≠ (0#i64) := by
          intro hcon; have : (0:ℤ) = 1 := by rw [← hjval, hcon]; rfl
          exact absurd this (by norm_num)
        refine ⟨(p1, p2), ?_, ?_, ?_⟩
        · -- goal: loopCont f (cont (p1,p2)) = ok (p1,p2)
          show loopCont (fun (m1, ans1) => min_steps_loop0_loop0.body d m1 ans1) (cont (p1, p2))
              = ok (p1, p2)
          show loop (fun (m1, ans1) => min_steps_loop0_loop0.body d m1 ans1) (p1, p2)
              = ok (p1, p2)
          rw [loop_step]
          show (min_steps_loop0_loop0.body d p1 p2)
              >>= loopCont (fun (m1, ans1) => min_steps_loop0_loop0.body d m1 ans1)
              = ok (p1, p2)
          rw [body_done d p1 p2 j hj hjne, bind_tc_ok]
          rfl
        · -- p1.val = (innerExtract fuel m ans d).1
          show p1.val = (innerExtract fuel m.val ans.val d.val).1
          obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
          have hfe : innerExtract (f' + 1) m.val ans.val d.val = (1, ans.val + d.val) := by
            show (if d.val ∣ m.val then _ else (m.val, ans.val)) = _
            rw [if_pos hdvd]
            -- innerExtract f' (m/d) (ans+d) d ; m/d = p1.val = 1
            have hmdiv : m.val / d.val = (1:ℤ) := by
              have : m.val / d.val = p1.val := hv1.symm
              rw [this, hp1one]
            rw [hmdiv]
            exact innerExtract_one f' (ans.val + d.val) d.val hd1
          rw [hfe]; exact hp1one
        · -- p2.val = (innerExtract fuel m ans d).2
          show p2.val = (innerExtract fuel m.val ans.val d.val).2
          obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
          have hfe : innerExtract (f' + 1) m.val ans.val d.val = (1, ans.val + d.val) := by
            show (if d.val ∣ m.val then _ else (m.val, ans.val)) = _
            rw [if_pos hdvd]
            have hmdiv : m.val / d.val = (1:ℤ) := by
              have : m.val / d.val = p1.val := hv1.symm
              rw [this, hp1one]
            rw [hmdiv]
            exact innerExtract_one f' (ans.val + d.val) d.val hd1
          rw [hfe]; exact hv2
      · -- m/d ≥ 2: recurse
        have hp1ge1 : 1 ≤ p1.val := by
          rw [hv1]
          obtain ⟨c, hc⟩ := hdvd
          have heq : m.val / d.val = c := by rw [hc, Int.mul_ediv_cancel_left c (by omega)]
          rw [heq]
          rcases lt_or_ge c 1 with hc0 | hc0
          · exfalso; have : c ≤ 0 := by omega
            nlinarith [hm1, hd2, hc]
          · exact hc0
        have hp1ge2 : 2 ≤ p1.val := by
          rcases lt_or_ge p1.val 2 with h | h
          · exfalso; apply hp1one; omega
          · exact h
        -- sum decreases
        have hdc : d.val + p1.val ≤ m.val := by
          rw [hv1]
          obtain ⟨c, hc⟩ := hdvd
          have heq : m.val / d.val = c := by rw [hc, Int.mul_ediv_cancel_left c (by omega)]
          rw [heq]
          -- d + c ≤ d * c, with d ≥ 2, c ≥ 2
          have hc2 : 2 ≤ c := by
            have : p1.val = c := hv1.trans heq
            omega
          nlinarith [hd2, hc2]
        have hnew_bound : p2.val + p1.val < 2 ^ 63 := by
          have e1 : p2.val + p1.val = ans.val + d.val + p1.val := by rw [hv2]
          omega
        have hnew_ans0 : 0 ≤ p2.val := by rw [hv2]; positivity
        have hlt : p1.val.toNat < m.val.toNat := by
          have hlt1 : p1.val < m.val := by omega
          omega
        have hfuel' : p1.val.toNat ≤ fuel - 1 := by omega
        have hlt' : p1.val.toNat < n := by rw [← hmn]; exact hlt
        obtain ⟨p, hpeq, hp1v, hp2v⟩ := IH p1.val.toNat hlt' p1 p2 d rfl (by omega) hd2
          hnew_ans0 hnew_bound (fuel - 1) hfuel'
        refine ⟨p, hpeq, ?_, ?_⟩
        · -- goal: p.1.val = (innerExtract fuel m ans d).1
          obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
          have heq : innerExtract (f' + 1) m.val ans.val d.val
              = innerExtract f' p1.val p2.val d := by
            show (if d.val ∣ m.val then _ else (m.val, ans.val)) = _
            rw [if_pos hdvd]
            congr 1
            · rw [show m.val / d.val = p1.val from hv1.symm]
            · rw [show ans.val + d.val = p2.val from hv2.symm]
          rw [heq]; exact hp1v
        · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
          have heq : innerExtract (f' + 1) m.val ans.val d.val
              = innerExtract f' p1.val p2.val d := by
            show (if d.val ∣ m.val then _ else (m.val, ans.val)) = _
            rw [if_pos hdvd]
            congr 1
            · rw [show m.val / d.val = p1.val from hv1.symm]
            · rw [show ans.val + d.val = p2.val from hv2.symm]
          rw [heq]; exact hp2v
    · -- nondivide case: terminates
      obtain ⟨i, hi, hiv⟩ := mod_ok m d (by omega)
      have hine : i ≠ (0#i64) := by
        intro hcon
        apply hdvd
        have hiv0 : i.val = 0 := by rw [hcon]; rfl
        rw [hiv] at hiv0
        exact Int.dvd_of_tmod_eq_zero hiv0
      rw [body_done d m ans i hi hine, bind_tc_ok]
      refine ⟨(m, ans), rfl, ?_, ?_⟩
      · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        show m.val = (innerExtract (f' + 1) m.val ans.val d.val).1
        unfold innerExtract; rw [if_neg hdvd]
      · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        show ans.val = (innerExtract (f' + 1) m.val ans.val d.val).2
        unfold innerExtract; rw [if_neg hdvd]

/-- One unfolding step of the outer loop. -/
theorem outer_loop_step (m ans d : Std.I64) :
    min_steps_loop0 m ans d =
      (min_steps_loop0.body m ans d) >>= loopCont
        (fun (m1, ans1, d1) => min_steps_loop0.body m1 ans1 d1) := by
  unfold min_steps_loop0
  exact loop_step _ _

/-- `d * d` reduces to `ok` with the wrapped value. -/
theorem mul_ok (d : Std.I64)
    (hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ d.val * d.val ∧ d.val * d.val < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ x : Std.I64, (d * d : Result Std.I64) = ok x ∧ x.val = d.val * d.val := by
  refine ⟨IScalar.ofIntCore (d.val * d.val) hb, ?_, ?_⟩
  · show IScalar.mul d d = _
    unfold IScalar.mul
    exact tryMk_ok_of_bounds hb
  · exact val_ofIntCore _ hb

/-- `d + 1` as a Result, when in range. -/
theorem add_one_ok (d : Std.I64)
    (hb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ d.val + (1:ℤ) ∧ d.val + (1:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ y : Std.I64, (d + 1#i64 : Result Std.I64) = ok y ∧ y.val = d.val + 1 := by
  refine ⟨IScalar.ofIntCore (d.val + 1) hb, ?_, ?_⟩
  · show IScalar.add d (1#i64) = _
    have h1 : (1#i64 : Std.I64).val = 1 := rfl
    have heq : IScalar.add d (1#i64) = IScalar.tryMk IScalarTy.I64 (d.val + (1#i64 : Std.I64).val) := rfl
    rw [heq, h1]
    exact tryMk_ok_of_bounds (by simpa using hb)
  · show (IScalar.ofIntCore (d.val + 1) hb).val = d.val + 1
    exact val_ofIntCore _ hb

/-- The second component of `innerExtract` is at least the starting accumulator
(for `a ≥ 0`, `d ≥ 0`). -/
theorem innerExtract_snd_nonneg (fuel : ℕ) (m a d : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ (innerExtract fuel m a d).2 := by
  induction fuel generalizing m a with
  | zero => simp only [innerExtract]; exact ha
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]; exact le_trans (by linarith) (ih (m / d) (a + d) (by linarith))
    · rw [if_neg h]; exact ha

/-- Reduction of the outer loop body when `d*d ≤ m`. -/
theorem body_outer_cont (d m ans x y m1 ans1 : Std.I64)
    (hdd : (d * d : Result Std.I64) = ok x)
    (hxv : x.val = d.val * d.val)
    (hlev : x.val ≤ m.val)
    (hinner : min_steps_loop0_loop0 m ans d = ok (m1, ans1))
    (hadd : (d + 1#i64 : Result Std.I64) = ok y)
    (hyv : y.val = d.val + 1) :
    min_steps_loop0.body m ans d = ok (ControlFlow.cont (m1, ans1, y)) := by
  unfold min_steps_loop0.body
  simp only [hdd, bind_ok]
  rw [if_pos (show x ≤ m by exact_mod_cast hlev)]
  simp only [bind_ok, hinner, hadd]
  rfl

/-- Reduction of the outer loop body when `¬ d*d ≤ m`. -/
theorem body_outer_done (d m ans x : Std.I64)
    (hdd : (d * d : Result Std.I64) = ok x)
    (hxv : x.val = d.val * d.val)
    (hlt : ¬ (x.val ≤ m.val)) :
    min_steps_loop0.body m ans d = ok (ControlFlow.done (m, ans)) := by
  unfold min_steps_loop0.body
  simp only [hdd, bind_ok]
  rw [if_neg (show ¬ (x ≤ m) by intro hcon; exact hlt (by exact_mod_cast hcon))]

/-- The first component of `innerExtract` never exceeds the starting `m` (for `m ≥ 1`, `d ≥ 2`). -/
theorem innerExtract_fst_le (fuel : ℕ) (m a d : ℤ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    (innerExtract fuel m a d).1 ≤ m := by
  induction fuel generalizing m a with
  | zero => simp [innerExtract]
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]
      have hle : m / d ≤ m := Int.ediv_le_self d (by omega)
      have hmd : d ≤ m := Int.le_of_dvd (by omega) h
      have h1lemd : 1 ≤ m / d := by
        rw [Int.le_ediv_iff_mul_le (by omega)]; omega
      exact le_trans (ih (m / d) (a + d) h1lemd) hle
    · rw [if_neg h]

/-- The first component of `innerExtract` stays at least `1` (for `m ≥ 1`, `d ≥ 2`). -/
theorem innerExtract_fst_pos (fuel : ℕ) (m a d : ℤ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    1 ≤ (innerExtract fuel m a d).1 := by
  induction fuel generalizing m a with
  | zero => simpa [innerExtract] using hm
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]
      have hmd : d ≤ m := Int.le_of_dvd (by omega) h
      have hge : 1 ≤ m / d := by
        rw [Int.le_ediv_iff_mul_le (by omega)]; omega
      exact ih (m / d) (a + d) hge
    · rw [if_neg h]; exact hm

/-- The sum of the two components of `innerExtract` never exceeds `2*m + a`
(for `m ≥ 1`, `d ≥ 2`, `a ≥ 0`). -/
theorem innerExtract_sum_le (fuel : ℕ) (m a d : ℤ) (hm : 1 ≤ m) (hd : 2 ≤ d)
    (ha : 0 ≤ a) :
    (innerExtract fuel m a d).1 + (innerExtract fuel m a d).2 ≤ 2 * m + a := by
  induction fuel generalizing m a with
  | zero => simp only [innerExtract]; omega
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]
      have hd0 : (0:ℤ) < d := by omega
      have hmd : d ≤ m := Int.le_of_dvd (by omega) h
      obtain ⟨k, hk2⟩ := h
      have hmk : m / d = k := by rw [hk2, Int.mul_ediv_cancel_left k (by omega)]
      have hk1 : 1 ≤ k := by nlinarith [hk2, hd0, hm]
      -- IH on (m/d, a+d): gives ≤ 2*(m/d) + (a+d); need ≤ 2*m + a
      have h1lemd : 1 ≤ m / d := by rw [hmk]; exact hk1
      have hIH := ih (m / d) (a + d) h1lemd (by omega)
      have hstep : 2 * (m / d) + (a + d) ≤ 2 * m + a := by
        rw [hmk]
        -- 2k + a + d ≤ 2*(d*k) + a ⟺ 2k + d ≤ 2*d*k
        nlinarith [hk1, hd]
      calc (innerExtract g (m / d) (a + d) d).1 + (innerExtract g (m / d) (a + d) d).2
          ≤ 2 * (m / d) + (a + d) := hIH
        _ ≤ 2 * m + a := hstep
    · rw [if_neg h]; omega

/-- Twice the first component plus the second never exceeds `2*m + a`
(for `m ≥ 1`, `d ≥ 2`, `a ≥ 0`). -/
theorem innerExtract_two_mul_le (fuel : ℕ) (m a d : ℤ) (hm : 1 ≤ m) (hd : 2 ≤ d)
    (ha : 0 ≤ a) :
    2 * (innerExtract fuel m a d).1 + (innerExtract fuel m a d).2 ≤ 2 * m + a := by
  induction fuel generalizing m a with
  | zero => simp only [innerExtract]; omega
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]
      have hd0 : (0:ℤ) < d := by omega
      have hmd : d ≤ m := Int.le_of_dvd (by omega) h
      obtain ⟨k, hk2⟩ := h
      have hmk : m / d = k := by rw [hk2, Int.mul_ediv_cancel_left k (by omega)]
      have hk1 : 1 ≤ k := by nlinarith [hk2, hd0, hm]
      have h1lemd : 1 ≤ m / d := by rw [hmk]; exact hk1
      have hIH := ih (m / d) (a + d) h1lemd (by omega)
      have hstep : 2 * (m / d) + (a + d) ≤ 2 * m + a := by
        rw [hmk]
        nlinarith [hk1, hd]
      calc 2 * (innerExtract g (m / d) (a + d) d).1 + (innerExtract g (m / d) (a + d) d).2
          ≤ 2 * (m / d) + (a + d) := hIH
        _ ≤ 2 * m + a := hstep
    · rw [if_neg h]

/-- The invariant `2 ≤ m ∨ 2 ≤ ans` is preserved by `innerExtract`. -/
theorem innerExtract_inv (fuel : ℕ) (m a d : ℤ) (hm : 1 ≤ m) (hd : 2 ≤ d)
    (ha : 0 ≤ a) (hinv : 2 ≤ m ∨ 2 ≤ a) :
    2 ≤ (innerExtract fuel m a d).1 ∨ 2 ≤ (innerExtract fuel m a d).2 := by
  induction fuel generalizing m a with
  | zero => simpa [innerExtract] using hinv
  | succ g ih =>
    unfold innerExtract
    by_cases h : d ∣ m
    · rw [if_pos h]
      have hmd : d ≤ m := Int.le_of_dvd (by omega) h
      have hmk : 1 ≤ m / d := by rw [Int.le_ediv_iff_mul_le (by omega)]; omega
      have hrhs : 2 ≤ a + d := by omega
      exact ih (m / d) (a + d) hmk (by omega) (Or.inr hrhs)
    · rw [if_neg h]; exact hinv

/-- Pure-nat measure-decrease lemma. -/
theorem measure_decrease (A B C D : ℕ) (h2 : B = D + 1) (h3 : A ≤ C) (h4 : D < 2 * C) :
    2 * A - B < 2 * C - D := by omega

/-- Characterization of the outer loop: starting from `(m, ans, d)` with the stated
preconditions, it terminates with a pair `(m', ans')` satisfying the invariant. -/
theorem outer_good : ∀ (n : ℕ) (B : ℕ) (m ans d : Std.I64),
    2 * m.val.toNat - d.val.toNat = n →
    2 * m.val.toNat + ans.val.toNat ≤ B → B ≤ 2000 →
    1 ≤ m.val → 2 ≤ d.val → d.val ≤ 1000 → m.val ≤ 1000 → 0 ≤ ans.val →
    (2 ≤ m.val ∨ 2 ≤ ans.val) →
    ∃ p : Std.I64 × Std.I64, min_steps_loop0 m ans d = ok p ∧
      1 ≤ p.1.val ∧ 0 ≤ p.2.val ∧ (2 ≤ p.1.val ∨ 2 ≤ p.2.val) ∧
      p.1.val + p.2.val ≤ 2000 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro B m ans d hμ hB hBb hm1 hd2 hdb hmb ha0 hinv
    rw [outer_loop_step]
    have hb2 : (2:ℤ) ^ (IScalarTy.I64.numBits - 1) = 2 ^ 63 := by
      have hnum : IScalarTy.I64.numBits = 64 := rfl
      rw [hnum]
    have hdd_small : -2 ^ (IScalarTy.I64.numBits - 1) ≤ d.val * d.val ∧
        d.val * d.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
      rw [hb2]
      constructor
      · nlinarith [hd2]
      · nlinarith [hd2, hdb]
    obtain ⟨x, hdd, hxv⟩ := mul_ok d hdd_small
    by_cases hcase : x.val ≤ m.val
    · -- cont case: d*d ≤ m
      have hbound : ans.val + m.val < 2 ^ 63 := by
        have hm0 : 0 ≤ m.val := by omega
        have ha0 : 0 ≤ ans.val := by omega
        have hmt : (m.val.toNat : ℤ) = m.val := Int.toNat_of_nonneg hm0
        have hat : (ans.val.toNat : ℤ) = ans.val := Int.toNat_of_nonneg ha0
        have hle : m.val + ans.val ≤ 2000 := by
          have : 2 * m.val.toNat + ans.val.toNat ≤ 2000 := le_trans hB hBb
          omega
        have : (2000:ℤ) < 2 ^ 63 := by norm_num
        omega
      obtain ⟨p, hpeq, hp1, hp2⟩ :=
        inner_char m.val.toNat m ans d rfl hm1 hd2 (by omega) hbound m.val.toNat (le_refl _)
      set m1 := (innerExtract m.val.toNat m.val ans.val d.val).1 with hm1def
      set ans1 := (innerExtract m.val.toNat m.val ans.val d.val).2 with hans1def
      have hinner : min_steps_loop0_loop0 m ans d = ok (p.1, p.2) := hpeq
      have hp1eq : p.1.val = m1 := by rw [hp1, hm1def]
      have hp2eq : p.2.val = ans1 := by rw [hp2, hans1def]
      have hm1le : m1 ≤ m.val := innerExtract_fst_le m.val.toNat m.val ans.val d.val hm1 hd2
      have hadd_small : -2 ^ (IScalarTy.I64.numBits - 1) ≤ d.val + (1:ℤ) ∧
          d.val + (1:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1) := by
        rw [hb2]; constructor <;> nlinarith [hd2, hdb]
      obtain ⟨y, hadd, hyv⟩ := add_one_ok d hadd_small
      rw [body_outer_cont d m ans x y p.1 p.2 hdd hxv hcase hinner hadd hyv,
          bind_tc_ok]
      have hμlt : 2 * p.1.val.toNat - y.val.toNat < n := by
        have hy : y.val = d.val + 1 := hyv
        have hp1le : p.1.val ≤ m.val := by rw [hp1eq]; exact hm1le
        have hp1pos : 1 ≤ p.1.val := by
          rw [hp1eq, hm1def]
          exact innerExtract_fst_pos m.val.toNat m.val ans.val d.val hm1 hd2
        have tn1 : (p.1.val.toNat : ℤ) = p.1.val := Int.toNat_of_nonneg (by omega)
        have tnm : (m.val.toNat : ℤ) = m.val := Int.toNat_of_nonneg (by omega)
        have tnd : (d.val.toNat : ℤ) = d.val := Int.toNat_of_nonneg (by omega)
        have tny : (y.val.toNat : ℤ) = y.val := Int.toNat_of_nonneg (by omega)
        have hpm : p.1.val.toNat ≤ m.val.toNat := by
          have := Int.toNat_le_toNat hp1le; omega
        have hydn : y.val.toNat = d.val.toNat + 1 := by omega
        have hp1n : 1 ≤ p.1.val.toNat := by
          have := Int.toNat_of_nonneg (show (0:ℤ) ≤ p.1.val by omega); omega
        have hdn : 2 ≤ d.val.toNat := by
          have := Int.toNat_of_nonneg (show (0:ℤ) ≤ d.val by omega); omega
        have hdltm : d.val.toNat < 2 * m.val.toNat := by
          have hdd_le : d.val * d.val ≤ m.val := by rw [← hxv]; exact hcase
          have hd0 : (0:ℤ) ≤ d.val := by omega
          have hm0 : (0:ℤ) ≤ m.val := by omega
          have hdt : (d.val.toNat : ℤ) = d.val := Int.toNat_of_nonneg hd0
          have hmt : (m.val.toNat : ℤ) = m.val := Int.toNat_of_nonneg hm0
          nlinarith [hdd_le, hd2, hd0, hm0]
        have key : 2 * p.1.val.toNat - y.val.toNat < 2 * m.val.toNat - d.val.toNat :=
          measure_decrease p.1.val.toNat y.val.toNat m.val.toNat d.val.toNat hydn hpm hdltm
        rw [← hμ]; exact key
      have hp2_0 : 0 ≤ p.2.val := by
        rw [hp2eq, hans1def]
        exact innerExtract_snd_nonneg m.val.toNat m.val ans.val d.val ha0 (by omega)
      have hbound_new : 2 * p.1.val.toNat + p.2.val.toNat ≤ B := by
        have htwo : 2 * p.1.val + p.2.val ≤ 2 * m.val + ans.val := by
          rw [hp1eq, hp2eq]
          exact innerExtract_two_mul_le m.val.toNat m.val ans.val d.val hm1 hd2 (by omega)
        have hm0 : 0 ≤ m.val := by omega
        have ha0 : 0 ≤ ans.val := by omega
        have hp1_0 : 0 ≤ p.1.val := by
          rw [hp1eq, hm1def]
          have := innerExtract_fst_pos m.val.toNat m.val ans.val d.val hm1 hd2
          omega
        have key : 2 * p.1.val.toNat + p.2.val.toNat ≤ 2 * m.val.toNat + ans.val.toNat := by
          have e1 : ((2 * p.1.val + p.2.val : ℤ)).toNat = 2 * p.1.val.toNat + p.2.val.toNat := by
            have hm2 : (0:ℤ) ≤ 2 * p.1.val := by positivity
            rw [Int.toNat_add (by positivity) (by positivity),
                Int.toNat_mul (by norm_num) (by positivity)]
            simp
          have e2 : ((2 * m.val + ans.val : ℤ)).toNat = 2 * m.val.toNat + ans.val.toNat := by
            have hm2 : (0:ℤ) ≤ 2 * m.val := by positivity
            rw [Int.toNat_add (by positivity) (by positivity),
                Int.toNat_mul (by norm_num) (by positivity)]
            simp
          have h := Int.toNat_le_toNat htwo
          rwa [e1, e2] at h
        exact le_trans key hB
      have hyb : y.val ≤ 1000 := by
        have hdd_le : d.val * d.val ≤ 1000 := by
          have : d.val * d.val ≤ m.val := by rw [← hxv]; exact hcase
          omega
        have : d.val ≤ 31 := by nlinarith [hd2]
        omega
      have hinv_new : 2 ≤ p.1.val ∨ 2 ≤ p.2.val := by
        rw [hp1eq, hp2eq]
        exact innerExtract_inv m.val.toNat m.val ans.val d.val hm1 hd2 (by omega) hinv
      have hy2 : 2 ≤ y.val := by rw [hyv]; omega
      have hy1000 : y.val ≤ 1000 := hyb
      have hp1_1000 : p.1.val ≤ 1000 := by
        have := hm1le; omega
      have hp1_1 : 1 ≤ p.1.val := by
        have := innerExtract_fst_pos m.val.toNat m.val ans.val d.val hm1 hd2
        rw [hp1eq, hm1def]; omega
      obtain ⟨p', hpeq', hp'1, hp'2, hp'inv, hp'sum⟩ :=
        IH (2 * p.1.val.toNat - y.val.toNat) hμlt B p.1 p.2 y rfl hbound_new hBb
          hp1_1 hy2 hy1000 hp1_1000 hp2_0 hinv_new
      refine ⟨p', ?_, hp'1, hp'2, hp'inv, hp'sum⟩
      exact hpeq'
    · -- done case: ¬ d*d ≤ m
      rw [body_outer_done d m ans x hdd hxv hcase, bind_tc_ok]
      refine ⟨(m, ans), rfl, hm1, by omega, hinv, ?_⟩
      show m.val + ans.val ≤ 2000
      omega

end Aegis.MinSteps

end -- Aegis.MinSteps.Helpers

/-!
# Specifications of `Aegis.MinSteps.min_steps`

LeetCode problem `2-keys-keyboard`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MinSteps

inductive Op where
  | copyAll
  | paste
  deriving DecidableEq, Repr

def Op.step : Op → ℤ × ℤ → ℤ × ℤ
  | .copyAll, st => (st.1, st.1)
  | .paste, st => (st.1 + st.2, st.2)

def runOps (st : ℤ × ℤ) : List Op → ℤ × ℤ
  | [] => st
  | o :: os => runOps (Op.step o st) os

def ReachesIn (n : ℤ) (k : ℕ) : Prop :=
  ∃ ops : List Op, ops.length = k ∧ (runOps (1, 0) ops).1 = n

def IsLeastStepCount (n r : ℤ) : Prop :=
  0 ≤ r ∧ ReachesIn n r.toNat ∧ ∀ k : ℕ, ReachesIn n k → r.toNat ≤ k

def IntPrime (m : ℤ) : Prop :=
  2 ≤ m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntOddPrime (m : ℤ) : Prop :=
  2 < m ∧ ∀ d : ℤ, 1 ≤ d → d ∣ m → d = 1 ∨ d = m

def IntComposite (m : ℤ) : Prop :=
  ∃ a b : ℤ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m

def IntPrimePower (n p : ℤ) (k : ℕ) : Prop :=
  IntPrime p ∧ 2 ≤ k ∧ n = p ^ k

def IntTwoPrimePower (n p q : ℤ) (a b : ℕ) : Prop :=
  IntPrime p ∧ IntPrime q ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧ n = p ^ a * q ^ b

def IntLeastPrimeDivisor (p n : ℤ) : Prop :=
  IntPrime p ∧ p ∣ n ∧ ∀ q : ℤ, IntPrime q → q ∣ n → p ≤ q

def FactorSums (n s : ℤ) : Prop :=
  ∃ l : List ℤ, (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n ∧ l.sum = s

/-- The function returns a result r and r is the least nonnegative integer k for which there exists a finite sequence of k operations, each operation being either Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes a state (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the k operations the screen equals n. The clipboard after the last operation is unconstrained.
  Preconditions: 1 <= n <= 1000 (n is the i64 parameter, interpreted as a mathematical integer). -/
theorem spec_1 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ IsLeastStepCount n.val r.val) := by
  sorry

/-- The function returns a result r; in particular, it does not fail, overflow, or panic on any input in this range.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_2 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r) := by
  sorry

/-- The function returns a result r and r >= 0.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_3 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 0 ≤ r.val) := by
  sorry

/-- The function returns a result r and r <= n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_4 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val ≤ n.val) := by
  sorry

/-- The function returns a result r and r >= 2.
  Preconditions: 2 <= n <= 1000. -/
theorem spec_5 (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val := by
  have hval2 : (2#i64 : Aeneas.Std.I64).val = 2 := rfl
  have hval0 : (0#i64 : Aeneas.Std.I64).val = 0 := rfl
  have hn0 : (0:ℤ) ≤ n.val := by omega
  have hmeasure : 2 * n.val.toNat - (2#i64 : Aeneas.Std.I64).val.toNat
      = 2 * n.val.toNat - (2#i64 : Aeneas.Std.I64).val.toNat := rfl
  have hbound : 2 * n.val.toNat + (0#i64 : Aeneas.Std.I64).val.toNat ≤ 2000 := by
    rw [hval0]; omega
  have hinv : 2 ≤ n.val ∨ 2 ≤ (0#i64 : Aeneas.Std.I64).val := Or.inl h1
  obtain ⟨p, hpeq, hp1, hp2, hpinv, hpsum⟩ :=
    Aegis.MinSteps.outer_good (2 * n.val.toNat - (2#i64 : Aeneas.Std.I64).val.toNat)
      2000 n (0#i64) (2#i64) rfl hbound
      (by norm_num) (by omega) (by rw [hval2]) (by rw [hval2]; omega)
      (by omega) (by rw [hval0]) hinv
  -- bounds for the possible sum p.2 + p.1
  have hbsum : -2 ^ (IScalarTy.I64.numBits - 1) ≤ p.2.val + p.1.val ∧
      p.2.val + p.1.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have hnum : IScalarTy.I64.numBits = 64 := rfl
    have hpow : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    rw [hnum, hpow]
    constructor <;> nlinarith [hp2, hp1, hpsum]
  obtain ⟨s, hs_eq, hsv⟩ := Aegis.MinSteps.add_ok p.2 p.1 hbsum
  -- min_steps n reduces via min_steps_loop0 n 0 2 = ok p
  have h1v : (1#i64 : Aeneas.Std.I64).val = 1 := rfl
  by_cases hgt : p.1 > 1#i64
  · -- result is p.2 + p.1 = ok s, with p.1.val ≥ 2 so s ≥ 2
    have hgtval : (1:ℤ) < p.1.val := by
      have hlt : (1#i64 : Aeneas.Std.I64) < p.1 := hgt
      have : (1#i64 : Aeneas.Std.I64).val < p.1.val := by exact_mod_cast hlt
      omega
    refine ⟨s, ?_, ?_⟩
    · show Aegis.MinSteps.min_steps n = ok s
      unfold Aegis.MinSteps.min_steps
      rw [hpeq]
      simp only [bind_ok]
      show (if p.1 > 1#i64 then p.2 + p.1 else ok p.2) = ok s
      rw [if_pos hgt, hs_eq]
    · rw [hsv]; omega
  · -- result is ok p.2; need 2 ≤ p.2.val
    have hle1 : ¬ (p.1 > 1#i64) := hgt
    have hp2ge : 2 ≤ p.2.val := by
      rcases hpinv with hpge | hpge
      · exfalso
        have hnot : ¬ (1 < p.1.val) := by
          intro hc
          apply hle1
          have : (1#i64 : Aeneas.Std.I64) < p.1 := by exact_mod_cast hc
          exact this
        omega
      · exact hpge
    refine ⟨p.2, ?_, ?_⟩
    · show Aegis.MinSteps.min_steps n = ok p.2
      unfold Aegis.MinSteps.min_steps
      rw [hpeq]
      simp only [bind_ok]
      show (if p.1 > 1#i64 then p.2 + p.1 else ok p.2) = ok p.2
      rw [if_neg hle1]
    · exact hp2ge

theorem spec_5_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 2 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 2 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = 0.
  Preconditions: n = 1. -/
theorem spec_6 (n : Aeneas.Std.I64) (hn : n.val = 1) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 1), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns a result r and r = 2.
  Preconditions: n = 2. -/
theorem spec_7 (n : Aeneas.Std.I64) (hn : n.val = 2) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (hn : n.val = 2), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = 2) := by
  sorry

/-- The function returns a result r and r >= 3.
  Preconditions: 3 <= n <= 1000. -/
theorem spec_8 (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 3 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ 3 ≤ r.val) := by
  sorry

/-- The function returns a result r and r = n.
  Preconditions: 1 <= n <= 1000 and n is an odd prime (n > 2 and its only positive divisors are 1 and n). -/
theorem spec_9 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hp : IntOddPrime n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = n.val) := by
  sorry

/-- The function returns a result r and r < n.
  Preconditions: 1 <= n <= 1000, n is composite, and n != 4. -/
theorem spec_10 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (hc : IntComposite n.val) (h4 : n.val ≠ 4), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val < n.val) := by
  sorry

/-- The function returns a result r and r = k * p.
  Preconditions: 1 <= n <= 1000 and n = p^k for some prime p and integer k >= 2. -/
theorem spec_11 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p : ℤ) (k : ℕ) (hpk : IntPrimePower n.val p k), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (k : ℤ) * p) := by
  sorry

/-- The function returns a result r and r = a * p + b * q.
  Preconditions: 1 <= n <= 1000 and n = p^a * q^b where p and q are distinct primes and a >= 1, b >= 1 are integers. -/
theorem spec_12 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000)
    (p q : ℤ) (a b : ℕ) (hpq : IntTwoPrimePower n.val p q a b), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ r.val = (a : ℤ) * p + (b : ℤ) * q) := by
  sorry

/-- The function returns a result r and n <= 2^r, where 2^r is the usual integer power and r is the nonnegative operation count.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_13 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ n.val ≤ (2 : ℤ) ^ r.val.toNat) := by
  sorry

/-- The function returns a result r and r >= p.
  Preconditions: 1 <= n <= 1000, n > 1, and p is the smallest prime divisor of n (the least prime p such that p divides n). -/
theorem spec_14 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) (hgt : 1 < n.val)
    (p : ℤ) (hp : IntLeastPrimeDivisor p n.val), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ p ≤ r.val) := by
  sorry

/-- The function returns a result r and there exists a finite sequence of exactly r operations, each being Copy All or Paste, starting from the state (screen = 1, clipboard = 0), where Copy All changes (s, c) to (s, s) and Paste changes (s, c) to (s + c, c), such that after the r operations the screen equals n.
  Preconditions: 1 <= n <= 1000. -/
theorem spec_15 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧ ReachesIn n.val r.val.toNat) := by
  sorry

/-- The function returns a result r; r = 0 when n = 1, and for n >= 2, r equals the sum of the prime factors of n counted with multiplicity (equivalently, the minimum over all factorizations n = a1 * ... * ak with each ai >= 2 of a1 + ... + ak).
  Preconditions: 1 <= n <= 1000. -/
theorem spec_16 (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000) :
    ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (n : Aeneas.Std.I64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 1000), ∃ r : Aeneas.Std.I64, Aegis.MinSteps.min_steps n = ok r ∧
      (n.val = 1 → r.val = 0) ∧
      (2 ≤ n.val →
        FactorSums n.val r.val ∧ ∀ s : ℤ, FactorSums n.val s → r.val ≤ s)) := by
  sorry

end AegisSpec.MinSteps
