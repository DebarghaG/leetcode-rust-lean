import Aegis.IsFascinating.Code.Funs
import Aeneas
import Aeneas.Std

/-
Proof of `spec_5` (check-if-the-number-is-fascinating).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsFascinating.Code.FascinatingSteps

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsFascinating

namespace Dev.Fascinating

/-- `lift` is just the `ok` coercion into the result monad. -/
theorem lift_ok' (α : Type) (x : α) : Aeneas.Std.lift x = ok x := rfl

/-- `tryMk` of an in-range value yields `ok`. -/
theorem tryMk_ok (x : Int) (hx : (-2^63 : Int) ≤ x ∧ x < 2^63) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x
      = ok ⟨(x % 2^64).toNat, by
          show (x % 2^64).toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
          rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
          omega⟩ := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt Aeneas.Std.IScalar.check_bounds
  have hc : decide (-(2:Int)^(Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2^(Aeneas.Std.IScalarTy.I64.numBits - 1)) = true := by
    rw [decide_eq_true_iff]
    show (-2^63 ≤ x ∧ x < 2^63)
    exact hx
  rw [dif_pos hc]
  congr 1

theorem val_mk (n : Nat) (h : n < 2 ^ 63)
    (hb : n < 2 ^ Aeneas.Std.IScalarTy.I64.numBits) :
    (⟨n, hb⟩ : Aeneas.Std.IScalar Aeneas.Std.IScalarTy.I64).val = n := by
  have hb : n < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; linarith
  unfold Aeneas.Std.IScalar.val
  show BitVec.toInt (BitVec.ofFin ⟨n, hb⟩ : BitVec _) = (n : Int)
  rw [BitVec.toInt_ofFin]
  have hn63 : (n : Int) < 2 ^ 63 := by exact_mod_cast h
  have hlt : (n : Int) < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    have h64 : (n : Int) < 2 ^ 64 := by linarith
    have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    calc (n : Int) < 2 ^ 64 := h64
      _ = 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by rw [this]
  have hge : -(2 ^ Aeneas.Std.IScalarTy.I64.numBits / 2 : Nat) ≤ (n : Int) := by
    have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [this]
    have : (0:Int) ≤ (n : Int) := by positivity
    linarith
  have hlt2 : (n : Int) < (2 ^ Aeneas.Std.IScalarTy.I64.numBits + 1) / 2 := by
    have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
    rw [this]
    have : (n : Int) < 2 ^ 63 := by exact_mod_cast h
    norm_num
    linarith
  rw [Int.bmod_eq_of_le hge hlt2]

/-- Build an `I64` from a nonnegative in-range integer, with known value. -/
def smk (n : Int) (h : (0 : Int) ≤ n ∧ n < 2^63) : Std.I64 :=
  ⟨(n % 2^64).toNat, by
    show (n % 2^64).toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega⟩

theorem smk_val (n : Int) (h : (0 : Int) ≤ n ∧ n < 2^63) :
    (smk n h).val = n := by
  have hnn : (0:Int) ≤ n := h.1
  have hlt : n < 2^63 := h.2
  have hmod : n % 2^64 = n := Int.emod_eq_of_lt hnn (by linarith)
  have htoNatval : (n % 2^64).toNat = n.toNat := by rw [hmod]
  have hlt63 : (n % 2^64).toNat < 2^63 := by
    rw [htoNatval]
    have := Int.toNat_of_nonneg hnn
    omega
  have hb : (n % 2^64).toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega
  have key := val_mk ((n % 2^64).toNat) hlt63 hb
  unfold smk
  rw [key]
  rw [htoNatval]
  exact Int.toNat_of_nonneg hnn

/-- Multiplication in the monad reduces to `ok v` for an in-range concrete product. -/
theorem mul_reduce (a b v : Std.I64) (h : a.val * b.val = v.val)
    (hnn : (0 : Int) ≤ a.val * b.val)
    (hub : a.val * b.val < 2^63) :
    a * b = ok v := by
  show Aeneas.Std.IScalar.mul a b = ok v
  unfold Aeneas.Std.IScalar.mul
  rw [tryMk_ok _ ⟨by linarith, by linarith⟩]
  congr 1
  rw [IScalar.val_eq_imp_iff, val_mk _ (by
    have : (a.val * b.val % 2^64).toNat = (a.val * b.val).toNat := by
      omega
    rw [this]; omega)]
  have hmod : (a.val * b.val % 2^64).toNat = v.val := by
    omega
  exact hmod

/-- Addition in the monad reduces to `ok v` for an in-range concrete sum. -/
theorem add_reduce (a b v : Std.I64) (h : a.val + b.val = v.val)
    (hnn : (0 : Int) ≤ a.val + b.val)
    (hub : a.val + b.val < 2^63) :
    a + b = ok v := by
  show Aeneas.Std.IScalar.add a b = ok v
  unfold Aeneas.Std.IScalar.add
  rw [tryMk_ok _ ⟨by linarith, by linarith⟩]
  congr 1
  rw [IScalar.val_eq_imp_iff, val_mk _ (by
    have : ((a.val + b.val) % 2^64).toNat = (a.val + b.val).toNat := by
      omega
    rw [this]; omega)]
  have hmod : ((a.val + b.val) % 2^64).toNat = v.val := by
    omega
  exact hmod

/-- Body reduces in the `k < d` case to doubling. -/
theorem body_cont (d bit k : Std.I64) (h : k < d) :
    add_digits_loop0_loop0.body d bit k
      = (do let bit1 ← bit * 2#i64; let k1 ← k + 1#i64; ok (cont (bit1, k1))) := by
  unfold add_digits_loop0_loop0.body
  rw [if_pos h]

/-- Body reduces in the `¬ k < d` case to done. -/
theorem body_done (d bit k : Std.I64) (h : ¬ k < d) :
    add_digits_loop0_loop0.body d bit k = ok (done bit) := by
  unfold add_digits_loop0_loop0.body
  rw [if_neg h]

theorem inner_loop_eq (d bit k : Std.I64) :
    add_digits_loop0_loop0 d bit k
      = Aeneas.Std.loop (fun p => add_digits_loop0_loop0.body d p.1 p.2) (bit, k) := by
  rfl

/-- Fixpoint equation of the inner loop. -/
theorem inner_fix (d bit k : Std.I64) :
    add_digits_loop0_loop0 d bit k
      = (do let r ← add_digits_loop0_loop0.body d bit k;
            match r with
            | cont (x1, x2) => add_digits_loop0_loop0 d x1 x2
            | done v => ok v) := by
  rw [inner_loop_eq]
  conv_lhs => rw [Aeneas.Std.loop]
  simp only [add_digits_loop0_loop0]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done v => rfl

/-- Result-monad associativity helper that keeps the inner-literal terms opaque. -/
theorem bind_cont_generic {β γ α δ : Type}
    (a : Result β) (b : Result γ) (g : δ → Result α) (z : β × γ → δ) :
    (((do let x ← a; let y ← b; ok (z (x, y))) >>= g))
      = (do let x ← a; let y ← b; g (z (x, y))) := by
  show (a >>= fun x => (b >>= fun y => ok (z (x, y)))) >>= g
      = a >>= fun x => (b >>= fun y => g (z (x, y)))
  simp only [bind_assoc, bind_tc_ok]

/-- Recursion of the inner loop in the running case. -/
theorem inner_rec (d bit k : Std.I64) (h : k < d) :
    add_digits_loop0_loop0 d bit k
      = (do let bit1 ← bit * 2#i64; let k1 ← k + 1#i64;
            add_digits_loop0_loop0 d bit1 k1) := by
  rw [inner_fix]
  conv_lhs => rw [body_cont d bit k h]
  exact bind_cont_generic (bit * 2#i64) (k + 1#i64) _ cont

/-- Helper: the value of a scalar `IScalar` equals `BitVec.toInt` of its bitvector. -/
theorem scalar_val_eq (x : Std.I64) : x.val = BitVec.toInt x.bv := rfl

/-- Mod reduction: `x % c = ok v` when `v.val = x.val tmod c.val` and `c ≠ 0`. -/
theorem mod_reduce (x c v : Std.I64) (hc : c.val ≠ 0)
    (hv : x.val.tmod c.val = v.val) :
    x % c = ok v := by
  show Aeneas.Std.IScalar.rem x c = ok v
  unfold Aeneas.Std.IScalar.rem
  have hne : ((c.val : Int) != 0) = true := by
    simp [hc]
  rw [if_pos hne]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt (x.bv.srem c.bv) = v.val
  rw [BitVec.toInt_srem]
  show x.val.tmod c.val = v.val
  exact hv

/-- Div reduction: `x / c = ok v` when `v.val = x.val tdiv c.val`, `c ≠ 0`,
    and `c ≠ -1` (so the signed-division overflow case cannot occur). -/
theorem div_reduce (x c v : Std.I64) (hc : c.val ≠ 0)
    (hcm : c.val ≠ -1)
    (hv : x.val.tdiv c.val = v.val) :
    x / c = ok v := by
  show Aeneas.Std.IScalar.div x c = ok v
  unfold Aeneas.Std.IScalar.div
  have hne : ((c.val : Int) != 0) = true := by
    simp [hc]
  rw [if_pos hne]
  have hguard : ¬(decide (x.val = IScalar.min Std.IScalarTy.I64) && decide (c.val = -1)) = true := by
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hcm h.2
  rw [if_pos hguard]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt (x.bv.sdiv c.bv) = v.val
  have hdisj : x.bv ≠ BitVec.intMin 64 ∨ c.bv ≠ (-1 : BitVec 64) := by
    right
    intro hc'
    apply hcm
    have h1 : c.val = BitVec.toInt c.bv := scalar_val_eq c
    rw [h1, hc']
    simp
  rw [BitVec.toInt_sdiv_of_ne_or_ne x.bv c.bv hdisj]
  show x.val.tdiv c.val = v.val
  exact hv

/-- When `d ≤ k`, the inner loop terminates immediately. -/
theorem inner_term (d bit k : Std.I64) (h : ¬ k < d) :
    add_digits_loop0_loop0 d bit k = ok bit := by
  rw [inner_fix]
  conv_lhs => rw [body_done d bit k h]
  simp only [bind_ok]

/-- Value of the inner loop: starting from `bit`, after running until `k` reaches `d`,
    the result is `ok v` for some `v` whose value is `bit.val * 2^(steps)`. -/
theorem inner_val : ∀ (t : ℕ) (d bit k : Std.I64), (d.val - k.val).toNat ≤ t → k.val ≤ d.val →
    (0 : Int) ≤ bit.val → (0 : Int) ≤ k.val →
    bit.val * 2 ^ ((d.val - k.val).toNat) < 2 ^ 62 → d.val < 2^63 →
    ∃ v : Std.I64, add_digits_loop0_loop0 d bit k = ok v ∧
      v.val = bit.val * 2 ^ ((d.val - k.val).toNat) := by
  intro t
  induction t with
  | zero =>
    intro d bit k ht hk hbitnn hknn hbound hd
    have hkd : ¬ k < d := by
      intro hlt
      have : k.val < d.val := hlt
      omega
    rw [inner_term d bit k hkd]
    refine ⟨bit, rfl, ?_⟩
    have hkeq : k.val = d.val := by omega
    rw [hkeq]; simp
  | succ s ih =>
    intro d bit k ht hk hbitnn hknn hbound hd
    rcases lt_or_ge k.val d.val with hlt | hge
    · -- running case: k < d
      have hkd : k < d := by exact_mod_cast hlt
      rw [inner_rec d bit k hkd]
      -- doubled value and successor value as explicit scalars
      have hbitlt : bit.val < 2 ^ 62 := by
        have hge1 : (1:Int) ≤ 2 ^ ((d.val - k.val).toNat) := one_le_pow₀ (by norm_num)
        nlinarith [hbound, hge1]
      have hb2lt : bit.val * 2 < 2 ^ 63 := by linarith
      have hv2range : (0:Int) ≤ bit.val * 2 ∧ bit.val * 2 < 2^63 := ⟨by linarith, hb2lt⟩
      set v2 : Std.I64 := smk (bit.val * 2) hv2range with hv2def
      have hv2val : v2.val = bit.val * 2 := by rw [hv2def]; exact smk_val _ _
      have hk1range : (0:Int) ≤ k.val + 1 ∧ k.val + 1 < 2^63 := ⟨by linarith, by omega⟩
      set vk : Std.I64 := smk (k.val + 1) hk1range with hvkdef
      have hvkval : vk.val = k.val + 1 := by rw [hvkdef]; exact smk_val _ _
      have hmul : bit * 2#i64 = ok v2 := by
        apply mul_reduce _ _ v2
        · show bit.val * (2#i64).val = v2.val; rw [hv2val]; rfl
        · show (0:Int) ≤ bit.val * (2#i64).val
          have h2 : (2#i64).val = 2 := rfl
          rw [h2]; linarith
        · show bit.val * (2#i64).val < 2^63
          have h2 : (2#i64).val = 2 := rfl
          rw [h2]; exact hb2lt
      have hadd : k + 1#i64 = ok vk := by
        apply add_reduce _ _ vk
        · show k.val + (1#i64).val = vk.val; rw [hvkval]; rfl
        · show (0:Int) ≤ k.val + (1#i64).val
          have h1 : (1#i64).val = 1 := rfl
          rw [h1]; linarith
        · show k.val + (1#i64).val < 2^63
          have h1 : (1#i64).val = 1 := rfl
          rw [h1]; omega
      rw [hmul]
      simp only [bind_ok]
      rw [hadd]
      simp only [bind_ok]
      -- goal: loop d v2 vk = ok (...)
      have hvkval' : vk.val = k.val + 1 := hvkval
      have hltv : k.val < d.val := hlt
      have hle : k.val ≤ d.val := hk
      have hv2val' : v2.val = bit.val * 2 := hv2val
      clear_value v2 vk
      have hstep : (d.val - (k.val + 1)).toNat + 1 = (d.val - k.val).toNat := by
        omega
      have heqv : d.val - vk.val = d.val - k.val - 1 := by rw [hvkval']; ring
      have hexp_eq : (d.val - (k.val + 1)).toNat + 1 = (d.val - k.val).toNat := hstep
      have hexpval : v2.val * 2 ^ ((d.val - vk.val).toNat)
          = bit.val * 2 ^ ((d.val - k.val).toNat) := by
        rw [hv2val, hvkval]
        -- goal: (bit*2) * 2^((d-(k+1)).toNat) = bit * 2^((d-k).toNat)
        conv_rhs => rw [← hstep, pow_succ]
        ring
      have hbound2 : v2.val * 2 ^ ((d.val - vk.val).toNat) < 2 ^ 62 := by
        rw [hexpval]; exact hbound
      have hv2nn : (0:Int) ≤ v2.val := by rw [hv2val]; linarith
      have hvknn : (0:Int) ≤ vk.val := by rw [hvkval]; linarith
      have htk : (d.val - vk.val).toNat ≤ s := by
        have h1 : d.val - vk.val = (d.val - k.val) - 1 := heqv
        have h2 : (d.val - k.val).toNat ≤ s + 1 := ht
        omega
      have hkd' : vk.val ≤ d.val := by
        rw [hvkval']; linarith
      obtain ⟨v, hv, hvval⟩ := ih d v2 vk htk hkd' hv2nn hvknn hbound2 hd
      refine ⟨v, hv, ?_⟩
      rw [hvval, hv2val, hvkval]
      -- v.val = (bit*2) * 2^((d - (k+1)).toNat); want = bit * 2^((d-k).toNat)
      have hexp : bit.val * 2 * 2 ^ ((d.val - (k.val + 1)).toNat)
          = bit.val * 2 ^ ((d.val - k.val).toNat) := by
        conv_rhs => rw [← hstep, pow_succ]
        ring
      exact hexp
    · -- terminated: k ≥ d, but k ≤ d so k = d
      have hkd : ¬ k < d := by
        intro hlt
        have : k.val < d.val := hlt
        omega
      rw [inner_term d bit k hkd]
      refine ⟨bit, rfl, ?_⟩
      have hkeq : k.val = d.val := by omega
      rw [hkeq]; simp

/-- And reduction: `(x &&& y).val = toInt (x.bv &&& y.bv)` holds definitionally. -/
theorem and_val (x y : Std.I64) :
    (x &&& y : Std.I64).val = BitVec.toInt (x.bv &&& y.bv) := rfl

/-- Or reduction: `(x ||| y).val = toInt (x.bv ||| y.bv)` holds definitionally. -/
theorem or_val (x y : Std.I64) :
    (x ||| y : Std.I64).val = BitVec.toInt (x.bv ||| y.bv) := rfl

/-- And reduce to `ok v`: give a value whose BitVec equals `x.bv &&& y.bv`. -/
theorem and_reduce (x y v : Std.I64) (hv : v.val = BitVec.toInt (x.bv &&& y.bv)) :
    (ok (x &&& y) : Result Std.I64) = ok v := by
  congr 1
  rw [IScalar.val_eq_imp_iff, and_val]; exact hv.symm

/-- Or reduce to `ok v`: give a value whose BitVec equals `x.bv ||| y.bv`. -/
theorem or_reduce (x y v : Std.I64) (hv : v.val = BitVec.toInt (x.bv ||| y.bv)) :
    (ok (x ||| y) : Result Std.I64) = ok v := by
  congr 1
  rw [IScalar.val_eq_imp_iff, or_val]; exact hv.symm

theorem lift_ok (r : Result Std.I64) : Aeneas.Std.lift r = ok r := by
  rfl

/-- Body reduces in the `x ≤ 0` case to `done bits`. -/
theorem outer_body_done (x bits : Std.I64) (h : ¬ x > 0#i64) :
    add_digits_loop0.body x bits = ok (done bits) := by
  unfold add_digits_loop0.body
  rw [if_neg h]

/-- Value of the inner loop on a single digit `d ∈ [1,9]` starting from `bit=1, k=0`:
    the result is `ok v` with `v.val = 2^d.val`. -/
theorem inner_digit_val (d : Std.I64) (hd1 : (1:Int) ≤ d.val) (hd9 : d.val ≤ 9) :
    ∃ v : Std.I64, add_digits_loop0_loop0 d 1#i64 0#i64 = ok v ∧ v.val = 2 ^ d.val.toNat := by
  have hdeq : (d.val - (0#i64).val).toNat = d.val.toNat := by
    have h0 : (0#i64).val = 0 := rfl
    rw [h0, Int.sub_zero]
  have hbound : (1#i64).val * 2 ^ ((d.val - (0#i64).val).toNat) < 2 ^ 62 := by
    have h1 : (1#i64).val = 1 := rfl
    rw [h1, hdeq]
    have hle : (2:Int) ^ d.val.toNat ≤ 2 ^ 9 := by
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have h512 : (2:Int) ^ 9 < 2 ^ 62 := by norm_num
    calc (1:Int) * 2 ^ d.val.toNat = 2 ^ d.val.toNat := by ring
      _ ≤ 2 ^ 9 := hle
      _ < 2 ^ 62 := h512
  have hdlt : d.val < 2 ^ 63 := by
    have h9 : d.val ≤ 9 := hd9
    have : (9:Int) < 2 ^ 63 := by norm_num
    linarith
  obtain ⟨v, hv, hvval⟩ := inner_val d.val.toNat d 1#i64 0#i64 (by rw [hdeq]) (by omega)
    (by norm_num) (by norm_num) hbound hdlt
  refine ⟨v, hv, ?_⟩
  rw [hvval]
  have h1 : (1#i64).val = 1 := rfl
  rw [h1, hdeq, one_mul]

/-- Outer-loop fixpoint equation. -/
theorem outer_fix (x bits : Std.I64) :
    add_digits_loop0 x bits
      = (do let r ← add_digits_loop0.body x bits;
            match r with
            | cont (x1, bits1) => add_digits_loop0 x1 bits1
            | done v => ok v) := by
  show add_digits_loop0 x bits = _
  unfold add_digits_loop0
  conv_lhs => rw [Aeneas.Std.loop]
  simp only [add_digits_loop0]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done v => rfl

/-- Positive body step: when the lowest digit is nonzero and there is no bit conflict,
    the body produces `cont (x/10, bits ||| bit)`. -/
theorem outer_body_pos_cont (x bits : Std.I64) (hx : x > 0#i64)
    (dm dx : Std.I64) (hmod : x % 10#i64 = ok dm) (hdiv : x / 10#i64 = ok dx)
    (bit : Std.I64)
    (hdne : dm ≠ 0#i64)
    (hinner : add_digits_loop0_loop0 dm 1#i64 0#i64 = ok bit)
    (hconf : bits &&& bit = 0#i64) :
    add_digits_loop0.body x bits
      = ok (cont (dx, bits ||| bit)) := by
  unfold add_digits_loop0.body
  rw [if_pos hx, hmod]
  simp only [bind_ok]
  rw [if_neg hdne]
  rw [hinner]
  simp only [bind_ok, lift_ok']
  have hcf : ¬ ((bits &&& bit != 0#i64) = true) := by rw [hconf]; decide
  rw [if_neg hcf]
  rw [hdiv]
  simp only [bind_ok]

/-- When `x ≤ 0`, `add_digits x bits = ok bits`. -/
theorem add_digits_done (x bits : Std.I64) (h : ¬ x > 0#i64) :
    add_digits x bits = ok bits := by
  show add_digits_loop0 x bits = ok bits
  rw [outer_fix, outer_body_done x bits h]
  simp only [bind_ok]

/-- One iteration of `add_digits` in the positive, no-conflict case. -/
theorem add_digits_step (x bits : Std.I64) (hx : x > 0#i64)
    (dm dx : Std.I64) (hmod : x % 10#i64 = ok dm) (hdiv : x / 10#i64 = ok dx)
    (bit : Std.I64) (hdne : dm ≠ 0#i64)
    (hinner : add_digits_loop0_loop0 dm 1#i64 0#i64 = ok bit)
    (hconf : bits &&& bit = 0#i64) :
    add_digits x bits = add_digits dx (bits ||| bit) := by
  show add_digits_loop0 x bits = _
  rw [outer_fix, outer_body_pos_cont x bits hx dm dx hmod hdiv bit hdne hinner hconf]
  simp only [bind_ok]

/-- Value of a bitwise OR of two concrete nonnegative in-range integers given by
    their natural-number values. -/
theorem smk_or_val (ma mb : Nat) (ha : (0:Int) ≤ (ma:Int) ∧ (ma:Int) < 2^63)
    (hb : (0:Int) ≤ (mb:Int) ∧ (mb:Int) < 2^63) :
    (smk (ma:Int) ha ||| smk (mb:Int) hb).val = ((ma ||| mb : Nat) : Int) := by
  have ha4 : (ma:Int) % 2^64 = (ma:Int) := Int.emod_eq_of_lt ha.1 (by linarith)
  have hb4 : (mb:Int) % 2^64 = (mb:Int) := Int.emod_eq_of_lt hb.1 (by linarith)
  -- toNat of each smk bitvector equals the natural value
  have hxtn : (smk (ma:Int) ha).bv.toNat = ma := by
    show ((ma:Int) % 2^64).toNat = ma
    rw [ha4]; omega
  have hxtlt : 2 * (smk (ma:Int) ha).bv.toNat < 2 ^ 64 := by
    rw [hxtn]; nlinarith [ha.2]
  have hytln : (smk (mb:Int) hb).bv.toNat = mb := by
    show ((mb:Int) % 2^64).toNat = mb
    rw [hb4]; omega
  have hytlt : 2 * (smk (mb:Int) hb).bv.toNat < 2 ^ 64 := by
    rw [hytln]; nlinarith [hb.2]
  show BitVec.toInt (((smk (ma:Int) ha : Std.I64).bv) ||| ((smk (mb:Int) hb : Std.I64).bv))
      = ((ma ||| mb : Nat) : Int)
  have hlt2 : 2 * ((smk (ma:Int) ha).bv ||| (smk (mb:Int) hb).bv).toNat
      < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    rw [BitVec.toNat_or, hxtn, hytln]
    show 2 * (ma ||| mb) < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
    have hma : ma < 2 ^ 63 := by exact_mod_cast ha.2
    have hmb : mb < 2 ^ 63 := by exact_mod_cast hb.2
    have horlt : ma ||| mb < 2 ^ 63 := Nat.or_lt_two_pow hma hmb
    nlinarith [horlt]
  rw [BitVec.toInt_eq_toNat_of_lt hlt2, BitVec.toNat_or, hxtn, hytln]

/-- Value of a bitwise AND of two concrete nonnegative in-range integers given by
    their natural-number values. -/
theorem smk_and_val (ma mb : Nat) (ha : (0:Int) ≤ (ma:Int) ∧ (ma:Int) < 2^63)
    (hb : (0:Int) ≤ (mb:Int) ∧ (mb:Int) < 2^63) :
    (smk (ma:Int) ha &&& smk (mb:Int) hb).val = ((ma &&& mb : Nat) : Int) := by
  have ha4 : (ma:Int) % 2^64 = (ma:Int) := Int.emod_eq_of_lt ha.1 (by linarith)
  have hb4 : (mb:Int) % 2^64 = (mb:Int) := Int.emod_eq_of_lt hb.1 (by linarith)
  have hxtn : (smk (ma:Int) ha).bv.toNat = ma := by
    show ((ma:Int) % 2^64).toNat = ma
    rw [ha4]; omega
  have hytln : (smk (mb:Int) hb).bv.toNat = mb := by
    show ((mb:Int) % 2^64).toNat = mb
    rw [hb4]; omega
  show BitVec.toInt (((smk (ma:Int) ha : Std.I64).bv) &&& ((smk (mb:Int) hb : Std.I64).bv))
      = ((ma &&& mb : Nat) : Int)
  have hlt2 : 2 * ((smk (ma:Int) ha).bv &&& (smk (mb:Int) hb).bv).toNat
      < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    rw [BitVec.toNat_and, hxtn, hytln]
    show 2 * (ma &&& mb) < 2 ^ Aeneas.Std.IScalarTy.I64.numBits
    rw [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
    have hma : ma < 2 ^ 63 := by exact_mod_cast ha.2
    have hle : ma &&& mb ≤ ma := Nat.and_le_left
    nlinarith [hle, hma]
  rw [BitVec.toInt_eq_toNat_of_lt hlt2, BitVec.toNat_and, hxtn, hytln]

/-- Range proof helper for small nonnegative integers. -/
theorem range_small (n : Int) (h0 : (0:Int) ≤ n) (hlt : n < 2^63) :
    (0:Int) ≤ n ∧ n < 2^63 := ⟨h0, hlt⟩

/-- Value of `prev ||| bit` when `prev` is a concrete nonnegative integer and
    `bit.bv.toNat` is known. -/
theorem or_val_of_bit (p bv nb : Nat)
    (hp : (0:Int) ≤ (p:Int) ∧ (p:Int) < 2^63) (hnb_lt : nb < 2^63)
    (bit : Std.I64)
    (hbit : bit.bv.toNat = bv) (hnb : nb = p ||| bv) :
    BitVec.toInt ((smk (p:Int) hp).bv ||| bit.bv) = (nb : Int) := by
  have hp4 : (p:Int) % 2^64 = (p:Int) := Int.emod_eq_of_lt hp.1 (by linarith)
  have hptn : (smk (p:Int) hp).bv.toNat = p := by
    show ((p:Int) % 2^64).toNat = p; rw [hp4]; omega
  have hplt : 2 * ((smk (p:Int) hp).bv ||| bit.bv).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_or, hptn, hbit]
    show 2 * (p ||| bv) < 2 ^ 64
    have hpp : p < 2^63 := by exact_mod_cast hp.2
    have hnb' : nb < 2^63 := hnb_lt
    rw [hnb] at hnb'
    have := Nat.or_lt_two_pow hpp hnb'
    omega
  rw [BitVec.toInt_eq_toNat_of_lt hplt, BitVec.toNat_or, hptn, hbit, hnb]

/-- Conflict `prev &&& bit = 0` when `prev` is a concrete nonnegative integer,
    `bit.bv.toNat` is known, and `p &&& bv = 0`. -/
theorem and_zero_of_bit (p bv : Nat)
    (hp : (0:Int) ≤ (p:Int) ∧ (p:Int) < 2^63) (bit : Std.I64)
    (hbit : bit.bv.toNat = bv) (h0 : p &&& bv = 0) :
    (smk (p:Int) hp) &&& bit = 0#i64 := by
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk (p:Int) hp).bv &&& bit.bv) = (0#i64).val
  have hp4 : (p:Int) % 2^64 = (p:Int) := Int.emod_eq_of_lt hp.1 (by linarith)
  have hptn : (smk (p:Int) hp).bv.toNat = p := by
    show ((p:Int) % 2^64).toNat = p; rw [hp4]; omega
  have hplt : 2 * ((smk (p:Int) hp).bv &&& bit.bv).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_and, hptn, hbit]
    show 2 * (p &&& bv) < 2 ^ 64
    rw [h0]; simp
  have heq : BitVec.toInt ((smk (p:Int) hp).bv &&& bit.bv)
      = ((smk (p:Int) hp).bv &&& bit.bv).toNat :=
    BitVec.toInt_eq_toNat_of_lt hplt
  rw [heq, BitVec.toNat_and, hptn, hbit, h0]
  rfl

/-! ### Concrete iteration steps of `add_digits`. -/

-- Step: add_digits 192 0 → add_digits 19 4
theorem add_digits_step1 :
    add_digits (smk 192 (by norm_num)) (smk 0 (by norm_num))
      = add_digits (smk 19 (by norm_num)) (smk 4 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 192 (by norm_num : (0:Int) ≤ (192:Int) ∧ (192:Int) < 2^63)) % 10#i64
      = ok (smk 2 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (192:Int).tmod (10#i64).val = (2:Int)
    rfl
  have hdiv : (smk 192 (by norm_num : (0:Int) ≤ (192:Int) ∧ (192:Int) < 2^63)) / 10#i64
      = ok (smk 19 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (192:Int).tdiv (10#i64).val = (19:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 2 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv4 : bit.val = 4 := by rw [hbitval, smk_val]; norm_num
  have h0 : (smk 0 (by norm_num : (0:Int) ≤ (0:Int) ∧ (0:Int) < 2^63)).bv.toNat = 0 := by
    show ((0:Int) % 2^64).toNat = 0; simp
  have h0lt : 2 * ((smk 0 (by norm_num)).bv &&& bit.bv).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_and, h0]; simp
  have hconf : (smk 0 (by norm_num)) &&& bit = 0#i64 := by
    rw [IScalar.val_eq_imp_iff]
    show BitVec.toInt ((smk 0 (by norm_num)).bv &&& bit.bv) = (0#i64).val
    have : BitVec.toInt ((smk 0 (by norm_num)).bv &&& bit.bv)
        = ((smk 0 (by norm_num)).bv &&& bit.bv).toNat :=
      BitVec.toInt_eq_toNat_of_lt h0lt
    rw [this, BitVec.toNat_and, h0, Nat.zero_and]
    rfl
  have hdne : (smk 2 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 2 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 192 (by norm_num)) (smk 0 (by norm_num))
    (by show (0:Int) < (smk 192 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 2 (by norm_num)) (smk 19 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 0 (by norm_num)).bv ||| bit.bv) = (smk 4 (by norm_num)).val
  rw [smk_val]
  have hb : (0:Int) ≤ bit.val := by rw [hbv4]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 4 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have h1lt : 2 * ((smk 0 (by norm_num)).bv ||| bit.bv).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_or, h0, Nat.zero_or, hbt]; norm_num
  rw [BitVec.toInt_eq_toNat_of_lt h1lt]
  rw [BitVec.toNat_or, h0, Nat.zero_or, hbt]
  norm_num

-- Step 2: add_digits 19 4 → add_digits 1 516
theorem add_digits_step2 :
    add_digits (smk 19 (by norm_num)) (smk 4 (by norm_num))
      = add_digits (smk 1 (by norm_num)) (smk 516 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 19 (by norm_num : (0:Int) ≤ (19:Int) ∧ (19:Int) < 2^63)) % 10#i64
      = ok (smk 9 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (19:Int).tmod (10#i64).val = (9:Int)
    rfl
  have hdiv : (smk 19 (by norm_num : (0:Int) ≤ (19:Int) ∧ (19:Int) < 2^63)) / 10#i64
      = ok (smk 1 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (19:Int).tdiv (10#i64).val = (1:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 9 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 512 := by rw [hbitval, smk_val]; norm_num
  have h4 : (smk 4 (by norm_num : (0:Int) ≤ (4:Int) ∧ (4:Int) < 2^63)).bv.toNat = 4 := by
    show ((4:Int) % 2^64).toNat = 4; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 512 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 4 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 4 512 (by norm_num) bit hbt (by decide)
  have hdne : (smk 9 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 9 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 19 (by norm_num)) (smk 4 (by norm_num))
    (by show (0:Int) < (smk 19 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 9 (by norm_num)) (smk 1 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 4 (by norm_num)).bv ||| bit.bv) = (smk 516 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 4 512 516 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 3: add_digits 1 516 → add_digits 0 518
theorem add_digits_step3 :
    add_digits (smk 1 (by norm_num)) (smk 516 (by norm_num))
      = add_digits (smk 0 (by norm_num)) (smk 518 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 1 (by norm_num : (0:Int) ≤ (1:Int) ∧ (1:Int) < 2^63)) % 10#i64
      = ok (smk 1 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (1:Int).tmod (10#i64).val = (1:Int)
    rfl
  have hdiv : (smk 1 (by norm_num : (0:Int) ≤ (1:Int) ∧ (1:Int) < 2^63)) / 10#i64
      = ok (smk 0 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (1:Int).tdiv (10#i64).val = (0:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 1 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 2 := by rw [hbitval, smk_val]; norm_num
  have h516 : (smk 516 (by norm_num : (0:Int) ≤ (516:Int) ∧ (516:Int) < 2^63)).bv.toNat = 516 := by
    show ((516:Int) % 2^64).toNat = 516; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 2 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 516 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 516 2 (by norm_num) bit hbt (by decide)
  have hdne : (smk 1 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 1 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 1 (by norm_num)) (smk 516 (by norm_num))
    (by show (0:Int) < (smk 1 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 1 (by norm_num)) (smk 0 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 516 (by norm_num)).bv ||| bit.bv) = (smk 518 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 516 2 518 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 4: add_digits 0 518 = ok 518
theorem add_digits_done4 :
    add_digits (smk 0 (by norm_num)) (smk 518 (by norm_num)) = ok (smk 518 (by norm_num)) :=
  add_digits_done _ _ (by show ¬ (0:Int) < (smk 0 (by norm_num)).val; rw [smk_val]; norm_num)

-- Step 5: add_digits 384 518 → add_digits 38 534
theorem add_digits_step5 :
    add_digits (smk 384 (by norm_num)) (smk 518 (by norm_num))
      = add_digits (smk 38 (by norm_num)) (smk 534 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 384 (by norm_num : (0:Int) ≤ (384:Int) ∧ (384:Int) < 2^63)) % 10#i64
      = ok (smk 4 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (384:Int).tmod (10#i64).val = (4:Int)
    rfl
  have hdiv : (smk 384 (by norm_num : (0:Int) ≤ (384:Int) ∧ (384:Int) < 2^63)) / 10#i64
      = ok (smk 38 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (384:Int).tdiv (10#i64).val = (38:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 4 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 16 := by rw [hbitval, smk_val]; norm_num
  have h518 : (smk 518 (by norm_num : (0:Int) ≤ (518:Int) ∧ (518:Int) < 2^63)).bv.toNat = 518 := by
    show ((518:Int) % 2^64).toNat = 518; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 16 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 518 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 518 16 (by norm_num) bit hbt (by decide)
  have hdne : (smk 4 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 4 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 384 (by norm_num)) (smk 518 (by norm_num))
    (by show (0:Int) < (smk 384 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 4 (by norm_num)) (smk 38 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 518 (by norm_num)).bv ||| bit.bv) = (smk 534 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 518 16 534 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 6: add_digits 38 534 → add_digits 3 790
theorem add_digits_step6 :
    add_digits (smk 38 (by norm_num)) (smk 534 (by norm_num))
      = add_digits (smk 3 (by norm_num)) (smk 790 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 38 (by norm_num : (0:Int) ≤ (38:Int) ∧ (38:Int) < 2^63)) % 10#i64
      = ok (smk 8 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (38:Int).tmod (10#i64).val = (8:Int)
    rfl
  have hdiv : (smk 38 (by norm_num : (0:Int) ≤ (38:Int) ∧ (38:Int) < 2^63)) / 10#i64
      = ok (smk 3 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (38:Int).tdiv (10#i64).val = (3:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 8 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 256 := by rw [hbitval, smk_val]; norm_num
  have h534 : (smk 534 (by norm_num : (0:Int) ≤ (534:Int) ∧ (534:Int) < 2^63)).bv.toNat = 534 := by
    show ((534:Int) % 2^64).toNat = 534; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 256 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 534 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 534 256 (by norm_num) bit hbt (by decide)
  have hdne : (smk 8 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 8 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 38 (by norm_num)) (smk 534 (by norm_num))
    (by show (0:Int) < (smk 38 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 8 (by norm_num)) (smk 3 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 534 (by norm_num)).bv ||| bit.bv) = (smk 790 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 534 256 790 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 7: add_digits 3 790 → add_digits 0 798
theorem add_digits_step7 :
    add_digits (smk 3 (by norm_num)) (smk 790 (by norm_num))
      = add_digits (smk 0 (by norm_num)) (smk 798 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 3 (by norm_num : (0:Int) ≤ (3:Int) ∧ (3:Int) < 2^63)) % 10#i64
      = ok (smk 3 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (3:Int).tmod (10#i64).val = (3:Int)
    rfl
  have hdiv : (smk 3 (by norm_num : (0:Int) ≤ (3:Int) ∧ (3:Int) < 2^63)) / 10#i64
      = ok (smk 0 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (3:Int).tdiv (10#i64).val = (0:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 3 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 8 := by rw [hbitval, smk_val]; norm_num
  have h790 : (smk 790 (by norm_num : (0:Int) ≤ (790:Int) ∧ (790:Int) < 2^63)).bv.toNat = 790 := by
    show ((790:Int) % 2^64).toNat = 790; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 8 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 790 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 790 8 (by norm_num) bit hbt (by decide)
  have hdne : (smk 3 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 3 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 3 (by norm_num)) (smk 790 (by norm_num))
    (by show (0:Int) < (smk 3 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 3 (by norm_num)) (smk 0 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 790 (by norm_num)).bv ||| bit.bv) = (smk 798 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 790 8 798 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 8: add_digits 0 798 = ok 798
theorem add_digits_done8 :
    add_digits (smk 0 (by norm_num)) (smk 798 (by norm_num)) = ok (smk 798 (by norm_num)) :=
  add_digits_done _ _ (by show ¬ (0:Int) < (smk 0 (by norm_num)).val; rw [smk_val]; norm_num)

-- Step 9: add_digits 576 798 → add_digits 57 862
theorem add_digits_step9 :
    add_digits (smk 576 (by norm_num)) (smk 798 (by norm_num))
      = add_digits (smk 57 (by norm_num)) (smk 862 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 576 (by norm_num : (0:Int) ≤ (576:Int) ∧ (576:Int) < 2^63)) % 10#i64
      = ok (smk 6 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (576:Int).tmod (10#i64).val = (6:Int)
    rfl
  have hdiv : (smk 576 (by norm_num : (0:Int) ≤ (576:Int) ∧ (576:Int) < 2^63)) / 10#i64
      = ok (smk 57 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (576:Int).tdiv (10#i64).val = (57:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 6 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 64 := by rw [hbitval, smk_val]; norm_num
  have h798 : (smk 798 (by norm_num : (0:Int) ≤ (798:Int) ∧ (798:Int) < 2^63)).bv.toNat = 798 := by
    show ((798:Int) % 2^64).toNat = 798; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 64 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 798 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 798 64 (by norm_num) bit hbt (by decide)
  have hdne : (smk 6 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 6 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 576 (by norm_num)) (smk 798 (by norm_num))
    (by show (0:Int) < (smk 576 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 6 (by norm_num)) (smk 57 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 798 (by norm_num)).bv ||| bit.bv) = (smk 862 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 798 64 862 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 10: add_digits 57 862 → add_digits 5 990
theorem add_digits_step10 :
    add_digits (smk 57 (by norm_num)) (smk 862 (by norm_num))
      = add_digits (smk 5 (by norm_num)) (smk 990 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 57 (by norm_num : (0:Int) ≤ (57:Int) ∧ (57:Int) < 2^63)) % 10#i64
      = ok (smk 7 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (57:Int).tmod (10#i64).val = (7:Int)
    rfl
  have hdiv : (smk 57 (by norm_num : (0:Int) ≤ (57:Int) ∧ (57:Int) < 2^63)) / 10#i64
      = ok (smk 5 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (57:Int).tdiv (10#i64).val = (5:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 7 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 128 := by rw [hbitval, smk_val]; norm_num
  have h862 : (smk 862 (by norm_num : (0:Int) ≤ (862:Int) ∧ (862:Int) < 2^63)).bv.toNat = 862 := by
    show ((862:Int) % 2^64).toNat = 862; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 128 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 862 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 862 128 (by norm_num) bit hbt (by decide)
  have hdne : (smk 7 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 7 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 57 (by norm_num)) (smk 862 (by norm_num))
    (by show (0:Int) < (smk 57 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 7 (by norm_num)) (smk 5 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 862 (by norm_num)).bv ||| bit.bv) = (smk 990 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 862 128 990 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 11: add_digits 5 990 → add_digits 0 1022
theorem add_digits_step11 :
    add_digits (smk 5 (by norm_num)) (smk 990 (by norm_num))
      = add_digits (smk 0 (by norm_num)) (smk 1022 (by norm_num)) := by
  have hc : (10#i64).val ≠ 0 := by decide
  have hmod : (smk 5 (by norm_num : (0:Int) ≤ (5:Int) ∧ (5:Int) < 2^63)) % 10#i64
      = ok (smk 5 (by norm_num)) := by
    apply mod_reduce _ _ _ hc
    show (5:Int).tmod (10#i64).val = (5:Int)
    rfl
  have hdiv : (smk 5 (by norm_num : (0:Int) ≤ (5:Int) ∧ (5:Int) < 2^63)) / 10#i64
      = ok (smk 0 (by norm_num)) := by
    apply div_reduce _ _ _ hc (by norm_num)
    show (5:Int).tdiv (10#i64).val = (0:Int)
    rfl
  obtain ⟨bit, hinner, hbitval⟩ := inner_digit_val (smk 5 (by norm_num))
    (by simp [smk_val]) (by simp [smk_val])
  have hbv : bit.val = 32 := by rw [hbitval, smk_val]; norm_num
  have h990 : (smk 990 (by norm_num : (0:Int) ≤ (990:Int) ∧ (990:Int) < 2^63)).bv.toNat = 990 := by
    show ((990:Int) % 2^64).toNat = 990; simp
  have hb : (0:Int) ≤ bit.val := by rw [hbv]; norm_num
  have hbnd : 2 * bit.bv.toNat < 2 ^ 64 := by
    have h := scalar_val_eq bit
    have : (0:Int) ≤ BitVec.toInt bit.bv := by rw [← h]; exact hb
    exact (BitVec.toInt_pos_iff).mp this
  have hbt : bit.bv.toNat = 32 := by
    have h := scalar_val_eq bit
    rw [show BitVec.toInt bit.bv = bit.bv.toNat from
      BitVec.toInt_eq_toNat_of_lt hbnd] at h
    omega
  have hconf : (smk 990 (by norm_num)) &&& bit = 0#i64 :=
    and_zero_of_bit 990 32 (by norm_num) bit hbt (by decide)
  have hdne : (smk 5 (by norm_num)) ≠ 0#i64 := by
    intro h
    have hv : (smk 5 (by norm_num)).val = (0#i64).val := congrArg (·.val) h
    rw [smk_val] at hv
    simp at hv
  have hstep := add_digits_step (smk 5 (by norm_num)) (smk 990 (by norm_num))
    (by show (0:Int) < (smk 5 (by norm_num)).val; rw [smk_val]; norm_num)
    (smk 5 (by norm_num)) (smk 0 (by norm_num)) hmod hdiv bit
    hdne hinner hconf
  rw [hstep]
  congr 1
  rw [IScalar.val_eq_imp_iff]
  show BitVec.toInt ((smk 990 (by norm_num)).bv ||| bit.bv) = (smk 1022 (by norm_num)).val
  rw [smk_val]
  exact or_val_of_bit 990 32 1022 (by norm_num) (by norm_num) bit hbt (by decide)

-- Step 12: add_digits 0 1022 = ok 1022
theorem add_digits_done12 :
    add_digits (smk 0 (by norm_num)) (smk 1022 (by norm_num))
      = ok (smk 1022 (by norm_num)) :=
  add_digits_done _ _ (by show ¬ (0:Int) < (smk 0 (by norm_num)).val; rw [smk_val]; norm_num)

/-- Chaining the first three steps: `add_digits 192 0 = ok 518`. -/
theorem add_digits_192 :
    add_digits (smk 192 (by norm_num)) (smk 0 (by norm_num)) = ok (smk 518 (by norm_num)) := by
  rw [add_digits_step1, add_digits_step2, add_digits_step3, add_digits_done4]

/-- Chaining steps 5–8: `add_digits 384 518 = ok 798`. -/
theorem add_digits_384 :
    add_digits (smk 384 (by norm_num)) (smk 518 (by norm_num))
      = ok (smk 798 (by norm_num)) := by
  rw [add_digits_step5, add_digits_step6, add_digits_step7, add_digits_done8]

/-- Chaining steps 9–12: `add_digits 576 798 = ok 1022`. -/
theorem add_digits_576 :
    add_digits (smk 576 (by norm_num)) (smk 798 (by norm_num))
      = ok (smk 1022 (by norm_num)) := by
  rw [add_digits_step9, add_digits_step10, add_digits_step11, add_digits_done12]

/-- Literal form: `add_digits 192 0 = ok 518`. -/
theorem add_digits_lit_192 :
    add_digits (192#i64) (0#i64) = ok (518#i64) := by
  have e1 : (192#i64 : Std.I64) = smk 192 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e0 : (0#i64 : Std.I64) = smk 0 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e518 : (518#i64 : Std.I64) = smk 518 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  rw [e1, e0, add_digits_192, e518]

/-- Literal form: `add_digits 384 518 = ok 798`. -/
theorem add_digits_lit_384 :
    add_digits (384#i64) (518#i64) = ok (798#i64) := by
  have e384 : (384#i64 : Std.I64) = smk 384 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e518 : (518#i64 : Std.I64) = smk 518 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e798 : (798#i64 : Std.I64) = smk 798 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  rw [e384, e518, add_digits_384, e798]

/-- Literal form: `add_digits 576 798 = ok 1022`. -/
theorem add_digits_lit_576 :
    add_digits (576#i64) (798#i64) = ok (1022#i64) := by
  have e576 : (576#i64 : Std.I64) = smk 576 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e798 : (798#i64 : Std.I64) = smk 798 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  have e1022 : (1022#i64 : Std.I64) = smk 1022 (by norm_num) :=
    IScalar.val_eq_imp _ _ (by rfl)
  rw [e576, e798, add_digits_576, e1022]

end Dev.Fascinating

end -- Aegis.IsFascinating.Code.FascinatingSteps

/-!
# Specifications of `Aegis.IsFascinating.is_fascinating`

LeetCode problem `check-if-the-number-is-fascinating`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.IsFascinating (is_fascinating)
open Dev.Fascinating

namespace AegisSpec.IsFascinating





def decDigitsRev (m : Nat) : List Nat :=
  if h : m = 0 then [] else (m % 10) :: decDigitsRev (m / 10)
termination_by m
decreasing_by
  have hpos : 0 < m := Nat.pos_of_ne_zero h
  omega

def decDigits (m : Nat) : List Nat := (decDigitsRev m).reverse

def fascinatingString (n : Nat) : List Nat :=
  decDigits n ++ decDigits (2 * n) ++ decDigits (3 * n)

def digitSet (m : Nat) : Finset Nat := (decDigits m).toFinset

/-- Whenever the function returns a result r, let S(n) be the decimal string obtained by writing n, then 2*n, then 3*n in base 10 without leading zeros. Then r = true if and only if len(S(n)) = 9, S(n) contains no digit '0', and for every d in {1,2,...,9}, the digit d occurs exactly once in S(n); otherwise r = false.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_1 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r →
      (r = true ↔
        (fascinatingString n.val.toNat).length = 9 ∧
        (∀ d, d ∈ fascinatingString n.val.toNat → d ≠ 0) ∧
        (∀ d, 1 ≤ d → d ≤ 9 → (fascinatingString n.val.toNat).count d = 1)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r →
      (r = true ↔
        (fascinatingString n.val.toNat).length = 9 ∧
        (∀ d, d ∈ fascinatingString n.val.toNat → d ≠ 0) ∧
        (∀ d, 1 ≤ d → d ≤ 9 → (fascinatingString n.val.toNat).count d = 1))) := by
  sorry

/-- For every n with 100 <= n <= 999, the function returns some result r of type Bool; it does not fail, panic, or overflow.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_2 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∃ r : Bool, is_fascinating n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∃ r : Bool, is_fascinating n = ok r) := by
  sorry

/-- Whenever the function returns a result r, r = false.
  Preconditions: n is a value of type Std.I64 with 334 <= n <= 999. -/
theorem spec_3 (n : Std.I64) (hlo : 334 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = false := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (n : Std.I64) (hlo : 334 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = false) := by
  sorry

/-- Whenever the function returns a result r, if r = true then the set of decimal digits appearing in n, the set appearing in 2*n, and the set appearing in 3*n are pairwise disjoint.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_4 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (Disjoint (digitSet n.val.toNat) (digitSet (2 * n.val.toNat)) ∧
       Disjoint (digitSet n.val.toNat) (digitSet (3 * n.val.toNat)) ∧
       Disjoint (digitSet (2 * n.val.toNat)) (digitSet (3 * n.val.toNat))) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (Disjoint (digitSet n.val.toNat) (digitSet (2 * n.val.toNat)) ∧
       Disjoint (digitSet n.val.toNat) (digitSet (3 * n.val.toNat)) ∧
       Disjoint (digitSet (2 * n.val.toNat)) (digitSet (3 * n.val.toNat)))) := by
  sorry

/-- Whenever the function returns a result r, r = true.
  Preconditions: n = 192. -/
theorem spec_5 (n : Std.I64) (hn : n.val = 192) :
    ∀ r, is_fascinating n = ok r → r = true := by
  have hn192 : n = (⟨192, by decide⟩ : Std.I64) := by
    exact IScalar.val_eq_imp n _ hn
  subst hn192
  intro r hr
  have hmul2 : (2#i64 * (192#i64) : Result Std.I64) = ok (384#i64) := by
    apply mul_reduce _ _ _ (by show (2:Int) * 192 = 384; rfl)
      (by show (0:Int) ≤ (2#i64).val * (192#i64).val; norm_num)
      (by show (2#i64).val * (192#i64).val < 2^63; norm_num)
  have hmul3 : (3#i64 * (192#i64) : Result Std.I64) = ok (576#i64) := by
    apply mul_reduce _ _ _ (by show (3:Int) * 192 = 576; rfl)
      (by show (0:Int) ≤ (3#i64).val * (192#i64).val; norm_num)
      (by show (3#i64).val * (192#i64).val < 2^63; norm_num)
  have h192 : Aegis.IsFascinating.is_fascinating (⟨192, by decide⟩ : Std.I64) = ok true := by
    show (do
      let seen ← Aegis.IsFascinating.add_digits (⟨192, by decide⟩ : Std.I64) 0#i64
      if seen = (-1)#i64 then ok false else
        let i ← 2#i64 * (⟨192, by decide⟩ : Std.I64)
        let seen1 ← Aegis.IsFascinating.add_digits i seen
        if seen1 = (-1)#i64 then ok false else
          let i1 ← 3#i64 * (⟨192, by decide⟩ : Std.I64)
          let seen2 ← Aegis.IsFascinating.add_digits i1 seen1
          if seen2 = (-1)#i64 then ok false else ok (seen2 = 1022#i64)) = ok true
    rw [show (⟨192, by decide⟩ : Std.I64) = (192#i64 : Std.I64) from
      IScalar.val_eq_imp _ _ (by rfl)]
    rw [add_digits_lit_192]
    simp only [bind_ok]
    rw [if_neg (by decide : ¬ ((518#i64 : Std.I64) = (-1)#i64))]
    rw [hmul2]
    simp only [bind_ok]
    rw [add_digits_lit_384]
    simp only [bind_ok]
    rw [if_neg (by decide : ¬ ((798#i64 : Std.I64) = (-1)#i64))]
    rw [hmul3]
    simp only [bind_ok]
    rw [add_digits_lit_576]
    simp only [bind_ok]
    rw [if_neg (by decide : ¬ ((1022#i64 : Std.I64) = (-1)#i64))]
    rfl
  rw [h192] at hr
  exact (Aeneas.Std.Result.ok_injective hr).symm

theorem spec_5_neg :
    ¬ (∀ (n : Std.I64) (hn : n.val = 192), ∀ r, is_fascinating n = ok r → r = true) := by
  sorry

/-- Whenever the function returns a result r, if r = true then the sum of all decimal digits in S(n) is 45.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_6 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (fascinatingString n.val.toNat).sum = 45 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (fascinatingString n.val.toNat).sum = 45) := by
  sorry

/-- Whenever the function returns a result r, if r = true then n is one of 192, 219, 273, or 327.
  Preconditions: n is a value of type Std.I64 with 100 <= n <= 999. -/
theorem spec_7 (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999) :
    ∀ r, is_fascinating n = ok r → r = true →
      (n.val = 192 ∨ n.val = 219 ∨ n.val = 273 ∨ n.val = 327) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (n : Std.I64) (hlo : 100 ≤ n.val) (hhi : n.val ≤ 999), ∀ r, is_fascinating n = ok r → r = true →
      (n.val = 192 ∨ n.val = 219 ∨ n.val = 273 ∨ n.val = 327)) := by
  sorry

end AegisSpec.IsFascinating
