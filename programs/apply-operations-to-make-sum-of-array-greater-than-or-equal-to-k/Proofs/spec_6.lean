import Aegis.MinOperations.Code.Funs

/-
Proof of `spec_6` (apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MinOperations.Helper

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.MinOperations

theorem ofIntCore_val (v : ℤ) (h : -2^(64-1) ≤ v ∧ v < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) v h).val = v := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [IScalarTy.numBits]
  rw [BitVec.toInt_eq_toNat_cond]
  obtain ⟨h1, h2⟩ := h
  have hisLt : (v % 2 ^ 64).toNat < 2 ^ 64 := by
    have : (0:ℤ) ≤ v % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
    have : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  have hnn : (0:ℤ) ≤ v % 2 ^ 64 := Int.emod_nonneg v (by norm_num)
  have hmval : (({ toFin := ⟨(v % 2 ^ 64).toNat, hisLt⟩ } : BitVec 64).toNat : ℤ) = v % 2 ^ 64 := by
    show ((v % 2 ^ 64).toNat : ℤ) = v % 2 ^ 64
    exact Int.toNat_of_nonneg hnn
  rw [hmval]
  have hge : (0:ℤ) ≤ v % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have hlt : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  split <;> omega

theorem bounds_I64 (v : ℤ) (h1 : -2^(64-1) ≤ v) (h2 : v < 2^(64-1)) :
    Aeneas.Std.IScalar.check_bounds IScalarTy.I64 v = true := by
  show decide (-2^(64-1) ≤ v ∧ v < 2^(64-1)) = true
  rw [decide_eq_true_eq]; exact ⟨h1, h2⟩

theorem i64_add (a b : Std.I64) (h1 : -2^(64-1) ≤ a.val + b.val) (h2 : a.val + b.val < 2^(64-1)) :
    ∃ c : Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val) ⟨h1, h2⟩, ?_, ofIntCore_val _ _⟩
  show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val + b.val) = _
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dite_eq_left (bounds_I64 (a.val + b.val) h1 h2)]
  rfl

theorem i64_sub (a b : Std.I64) (h1 : -2^(64-1) ≤ a.val - b.val) (h2 : a.val - b.val < 2^(64-1)) :
    ∃ c : Std.I64, a - b = ok c ∧ c.val = a.val - b.val := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (ty := IScalarTy.I64) (a.val - b.val) ⟨h1, h2⟩, ?_, ofIntCore_val _ _⟩
  show Aeneas.Std.IScalar.tryMk IScalarTy.I64 (a.val - b.val) = _
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dite_eq_left (bounds_I64 (a.val - b.val) h1 h2)]
  rfl

theorem i64_div (a b : Std.I64) (hb : b.val ≠ 0) (hno : ¬ (a.val = IScalar.min IScalarTy.I64 ∧ b.val = -1))
    (hr : 0 ≤ a.val.tdiv b.val ∧ a.val.tdiv b.val < 2^(64-1)) :
    ∃ c : Std.I64, a / b = ok c ∧ c.val = a.val.tdiv b.val := by
  have key : a / b = Aeneas.Std.IScalar.div a b := rfl
  rw [key]
  unfold Aeneas.Std.IScalar.div
  have hbne : ((b.val : ℤ) != 0) = true := by
    simpa using hb
  rw [if_pos hbne]
  have hc : ¬((decide (a.val = IScalar.min IScalarTy.I64) && decide (b.val = -1)) = true) := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rintro ⟨h1, h2⟩
    exact hno ⟨h1, h2⟩
  rw [if_pos hc]
  refine ⟨a.bv.sdiv b.bv#iscalar, rfl, ?_⟩
  show (a.bv.sdiv b.bv).toInt = a.val.tdiv b.val
  rw [BitVec.toInt_sdiv]
  have h1 : (0:ℤ) ≤ a.val.tdiv b.val := hr.1
  have h2 : a.val.tdiv b.val < 2 ^ 63 := hr.2
  show (a.val.tdiv b.val).bmod (2 ^ 64) = a.val.tdiv b.val
  apply Int.bmod_eq_of_le <;> omega

/-- Range bound helper: any value arising from inputs bounded by `K ≤ 100000`
    stays in `[-2^63, 2^63)`. We just need concrete inequalities at each site. -/
theorem i64_one_le (x : Std.I64) (hx : 1 ≤ x.val) : x.val ≠ 0 := by omega



@[simp] theorem i64_one_val : (1#i64).val = 1 := rfl

theorem min_operations_loop_body_le
    (k best x : Std.I64) (hx : 1 ≤ x.val) (hxk : x.val ≤ k.val) (hk1 : 1 ≤ k.val)
    (hku : k.val ≤ 100000) (hk2 : 2 ≤ k.val) (hbest : 1 ≤ best.val) :
    ∃ best1 x1 : Std.I64,
      min_operations_loop.body k best x =
        ok (ControlFlow.cont (best1, x1) :
            ControlFlow (Std.I64 × Std.I64) Std.I64) ∧
        x1.val = x.val + 1 ∧ 1 ≤ best1.val := by
  have hxne : x.val ≠ 0 := by omega
  -- k + x
  obtain ⟨i, hi, hiv⟩ := i64_add k x
    (by omega) (by omega)
  -- i - 1
  obtain ⟨i1, hi1, hi1v⟩ := i64_sub i (1#i64)
    (by simp only [i64_one_val]; omega)
    (by simp only [i64_one_val]; omega)
  have hi1eq : i1.val = k.val + x.val - 1 := by rw [hi1v, i64_one_val, hiv]
  -- i1 / x  (copies)
  obtain ⟨copies, hcopies, hcv⟩ := i64_div i1 x hxne
    (by
      rintro ⟨_, hb⟩
      have hxm1 : x.val = -1 := by simpa using hb
      omega)
    (by
      have hc0 : 0 ≤ i1.val.tdiv x.val :=
        Int.tdiv_nonneg (by omega) (by omega)
      have hc1 : i1.val.tdiv x.val ≤ i1.val :=
        Int.tdiv_le_self _ (by omega)
      have h2 : (2:ℤ) ^ (64 - 1) > 199999 := by norm_num
      omega)
  have hcopies_lb : 0 ≤ copies.val := by
    rw [hcv]; exact Int.tdiv_nonneg (by omega) (by omega)
  have hcopies_ub : copies.val ≤ 199999 := by
    rw [hcv]
    have hc1 : i1.val.tdiv x.val ≤ i1.val := Int.tdiv_le_self _ (by omega)
    omega
  have hcopies_ge1 : 1 ≤ copies.val := by
    rw [hcv]
    apply Int.le_tdiv_of_mul_le (by omega)
    simp only [one_mul]; omega
  -- copies * x ≥ k (since copies = ceil((k+x-1)/x))
  have hcx : k.val ≤ copies.val * x.val := by
    have key : i1.val.tdiv x.val * x.val + i1.val.tmod x.val = i1.val :=
      Int.tdiv_mul_add_tmod i1.val x.val
    have hmod_nonneg : 0 ≤ i1.val.tmod x.val := Int.tmod_nonneg _ (by omega)
    have hmod_lt : i1.val.tmod x.val < x.val := Int.tmod_lt_of_pos _ (by omega)
    rw [← hcv] at key
    rw [hi1eq] at key hmod_nonneg hmod_lt
    nlinarith [key, hmod_nonneg, hmod_lt]
  -- operations = i2 + i3, where i2 = x-1, i3 = copies-1
  have h1v : (1#i64).val = 1 := rfl
  obtain ⟨i2, hi2, hi2v⟩ := i64_sub x (1#i64)
    (by simp only [h1v]; omega)
    (by simp only [h1v]; omega)
  obtain ⟨i3, hi3, hi3v⟩ := i64_sub copies (1#i64)
    (by simp only [h1v]; omega)
    (by simp only [h1v]; omega)
  have hi2val : i2.val = x.val - 1 := by rw [hi2v, h1v]
  have hi3val : i3.val = copies.val - 1 := by rw [hi3v, h1v]
  obtain ⟨ops, hops, hopsv⟩ := i64_add i2 i3
    (by omega)
    (by omega)
  have hopseq : ops.val = (x.val - 1) + (copies.val - 1) := by
    rw [hopsv, hi2val, hi3val]
  have hops_ge1 : 1 ≤ ops.val := by
    rw [hopseq]
    rcases lt_or_ge x.val 2 with hxlt | hxge
    · -- x.val = 1, then copies.val ≥ k.val ≥ 2
      have hx1 : x.val = 1 := by omega
      have : k.val ≤ copies.val := by rw [hx1] at hcx; simpa using hcx
      omega
    · omega
  have hbest_ge1 : 1 ≤ best.val := by omega
  -- the result of x + 1#i64 as a Result computation
  obtain ⟨x1, hx1eq, hx1val⟩ := i64_add x (1#i64)
    (by simp only [h1v]; omega)
    (by simp only [h1v]; omega)
  refine ⟨(if ops < best then ops else best), x1, ?_, ?_, ?_⟩
  · -- reduce the body
    have hxkI : x ≤ k := by
      have : (x ≤ k) = (x.val ≤ k.val) := by
        cases x; cases k; simp [Std.I64]
      rw [this]; exact hxk
    simp only [min_operations_loop.body, if_pos hxkI,
      hi, hi1, hcopies, hi2, hi3, hops, hx1eq, bind_ok]
    split
    · simp only [bind_ok]
    · simp only [bind_ok]
  · exact hx1val
  · -- 1 ≤ best1.val
    split <;> omega

set_option maxRecDepth 4000 in
/-- One unfolding step of the loop. -/
theorem min_operations_loop_step (k best x : Std.I64) :
    min_operations_loop k best x =
      (do let r ← min_operations_loop.body k best x
          match r with
            | ControlFlow.cont c => min_operations_loop k c.1 c.2
            | ControlFlow.done d => ok d) := by
  rw [min_operations_loop.eq_def, Aeneas.Std.loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- Termination invariant: for inputs with `2 ≤ k`, `1 ≤ best`, `1 ≤ x`, the
    loop terminates with a result whose value is at least `1`. -/
theorem min_operations_loop_terminates (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : 2 ≤ k.val)
    (hku : k.val ≤ 100000) :
    ∀ n (best x : Std.I64), 1 ≤ best.val → 1 ≤ x.val →
      (k.val - x.val + 1).toNat ≤ n →
      ∃ res : Std.I64, min_operations_loop k best x = ok res ∧ 1 ≤ res.val := by
  intro n
  induction n with
  | zero =>
    intro best x hbest hx hmeas
    -- measure ≤ 0 forces x.val > k.val
    have hxk : k.val < x.val := by omega
    have hstep := min_operations_loop_step k best x
    have hbd : min_operations_loop.body k best x = ok (ControlFlow.done best) := by
      simp only [min_operations_loop.body]
      rw [if_neg (by exact fun h => absurd h (by exact_mod_cast not_le.mpr hxk))]
    rw [hbd] at hstep
    exact ⟨best, by simpa using hstep, hbest⟩
  | succ m ih =>
    intro best x hbest hx hmeas
    rcases le_or_gt x.val k.val with hxk | hxk
    · obtain ⟨best1, x1, hbody, hx1v, hbest1⟩ :=
        min_operations_loop_body_le k best x hx hxk hk1 hku hk2 hbest
      have hstep := min_operations_loop_step k best x
      rw [hbody] at hstep
      -- recurse on (best1, x1) with measure decreased
      have hmeasure : (k.val - x1.val + 1).toNat ≤ m := by
        rw [hx1v]
        omega
      have hx1 : 1 ≤ x1.val := by omega
      obtain ⟨res, hres, hres1⟩ := ih best1 x1 hbest1 hx1 hmeasure
      refine ⟨res, ?_, hres1⟩
      rw [hstep]
      simp only [bind_ok]
      exact hres
    · -- x > k: terminate
      have hstep := min_operations_loop_step k best x
      have hbd : min_operations_loop.body k best x = ok (ControlFlow.done best) := by
        simp only [min_operations_loop.body]
        rw [if_neg (by exact fun h => absurd h (by exact_mod_cast not_le.mpr hxk))]
      rw [hbd] at hstep
      exact ⟨best, by simpa using hstep, hbest⟩

/-- Unfolding of `min_operations`. -/
theorem min_operations_def (k : Std.I64) :
    min_operations k =
      (do let best ← k - 1#i64
          min_operations_loop k best 1#i64) := rfl

/-- Injectivity of `ok` on the coinductive `Result`: from `ok a = ok b` we recover `a = b`. -/
theorem ok_val_inj {α : Type} (a b : α) (h : ok a = ok b) : a = b := by
  unfold Result at h
  have h1 := congrArg
    (fun (t : Aeneas.Data.Coinductive.CoInd (Data.Coinductive.ITreeF RustEffect α)) =>
      Aeneas.Data.Coinductive.CoInd.approx t 1) h
  simp only [Aeneas.Data.Coinductive.PF.map, Aeneas.Data.Coinductive.PF.unpack,
    Aeneas.Data.Coinductive.PF.pack] at h1
  injection h1

/-- For `2 ≤ k`, the result of `min_operations` has value at least `1`. -/
theorem min_operations_ge_one (k : Std.I64) (hk2 : 2 ≤ k.val) (hku : k.val ≤ 100000) :
    ∀ r : Std.I64, min_operations k = ok r → 1 ≤ r.val := by
  intro r hr
  -- k - 1#i64 = ok (k.val - 1)
  obtain ⟨b, hb, hbv⟩ := i64_sub k (1#i64)
    (by simp only [i64_one_val]; omega)
    (by simp only [i64_one_val]; omega)
  have hb1 : 1 ≤ b.val := by rw [hbv, i64_one_val]; omega
  -- unfold min_operations
  rw [min_operations_def] at hr
  rw [hb, bind_ok] at hr
  -- now hr : min_operations_loop k b (1#i64) = ok r
  have hmeasure : (k.val - (1#i64).val + 1).toNat ≤ 100000 := by
    simp only [i64_one_val]; omega
  obtain ⟨res, hres, hres1⟩ :=
    min_operations_loop_terminates k (by omega) hk2 hku 100000 b (1#i64) hb1 (by rfl) hmeasure
  rw [hres] at hr
  -- hr : ok res = ok r, so r = res
  have hrr : r = res := (ok_val_inj res r hr).symm
  rw [hrr]; exact hres1

/-- For `k = 1`, the result of `min_operations` is `0`. -/
theorem min_operations_one (k : Std.I64) (hk : k.val = 1) :
    ∀ r : Std.I64, min_operations k = ok r → r.val = 0 := by
  intro r hr
  -- k - 1#i64 = ok 0
  obtain ⟨b, hb, hbv⟩ := i64_sub k (1#i64)
    (by simp only [i64_one_val]; omega)
    (by simp only [i64_one_val]; omega)
  have hb0 : b.val = 0 := by rw [hbv, i64_one_val, hk]; omega
  rw [min_operations_def, hb, bind_ok] at hr
  -- hr : min_operations_loop k b (1#i64) = ok r
  -- First iteration: x = 1 ≤ k
  have hkI : (1#i64) ≤ k := by
    have heq : ((1#i64) ≤ k) = ((1#i64).val ≤ k.val) := by
      cases (1#i64); cases k; simp [Std.I64]
    rw [heq]; simp only [i64_one_val]; omega
  have hstep := min_operations_loop_step k b (1#i64)
  -- Compute the body fully.
  -- Bind values:
  obtain ⟨i, hi, hiv⟩ := i64_add k (1#i64) (by simp only [i64_one_val]; omega) (by simp only [i64_one_val]; omega)
  obtain ⟨i1, hi1, hi1v⟩ := i64_sub i (1#i64) (by simp only [i64_one_val]; omega) (by simp only [i64_one_val]; omega)
  have hi1val : i1.val = k.val := by rw [hi1v, i64_one_val, hiv]; ring_nf; omega
  obtain ⟨copies, hcopies, hcv⟩ := i64_div i1 (1#i64) (by simp only [i64_one_val]; omega)
    (by
      rintro ⟨_, hb⟩
      rw [i64_one_val] at hb
      omega)
    (by
      have hv : ((1#i64).val : ℤ) = 1 := rfl
      rw [hv]
      refine ⟨Int.tdiv_nonneg (by omega) (by omega), ?_⟩
      have h2 : (2:ℤ) ^ (64 - 1) > 199999 := by norm_num
      have hle : i1.val.tdiv 1 ≤ i1.val := Int.tdiv_le_self _ (by omega)
      omega)
  have hcopiesval : copies.val = 1 := by
    rw [hcv]; simp only [i64_one_val, Int.tdiv_one, hi1val, hk]
  obtain ⟨i2, hi2, hi2v⟩ := i64_sub (1#i64) (1#i64) (by simp only [i64_one_val]; omega) (by simp only [i64_one_val]; omega)
  obtain ⟨i3, hi3, hi3v⟩ := i64_sub copies (1#i64) (by simp only [i64_one_val]; omega) (by simp only [i64_one_val]; omega)
  have hi2val : i2.val = 0 := by rw [hi2v, i64_one_val]; omega
  have hi3val : i3.val = 0 := by rw [hi3v, i64_one_val, hcopiesval]; omega
  obtain ⟨ops, hops, hopsv⟩ := i64_add i2 i3 (by omega) (by omega)
  have hopsv0 : ops.val = 0 := by rw [hopsv, hi2val, hi3val]; omega
  obtain ⟨x1b, hx1b, hx1bval⟩ := i64_add (1#i64) (1#i64)
    (by simp only [i64_one_val]; omega) (by simp only [i64_one_val]; omega)
  -- The body: best1 := if ops < b then ops else b, with ops.val = 0, b.val = 0
  -- condition (ops < b) is (0 < 0) = false, so best1 = b, value 0.
  have hcond : ¬ (ops < b) := by
    have heq : (ops < b) = (ops.val < b.val) := by
      cases ops; cases b; simp [Std.I64]
    rw [heq, hopsv0, hb0]; omega
  -- reduce body to concrete cont
  have hbody : min_operations_loop.body k b (1#i64) = ok (ControlFlow.cont (b, x1b)) := by
    simp only [min_operations_loop.body, if_pos hkI, hi, hi1, hcopies, hi2, hi3, hops,
      if_neg hcond, hx1b, bind_ok]
  rw [hbody] at hstep
  -- hstep : min_operations_loop k b (1#i64) = (do-block reducing to min_operations_loop k b x1b)
  rw [hstep] at hr
  simp only [bind_ok] at hr
  -- now hr : min_operations_loop k b x1b = ok r
  -- Second iteration: x1b = 2 > k = 1, so done b = b, value 0
  have hx1bk : k.val < x1b.val := by rw [hx1bval, i64_one_val]; omega
  have hbd2 : min_operations_loop.body k b x1b = ok (ControlFlow.done b) := by
    simp only [min_operations_loop.body]
    rw [if_neg (by exact fun h => absurd h (by exact_mod_cast not_le.mpr hx1bk))]
  have hstep2 := min_operations_loop_step k b x1b
  rw [hbd2] at hstep2
  rw [hstep2] at hr
  -- hr : (do let r ← ok (done b); match ... ) = ok r, reduces to ok b = ok r
  simp only [bind_ok] at hr
  -- hr : ok b = ok r
  have hrb : r = b := (ok_val_inj b r hr).symm
  rw [hrb]; exact hb0

end Aegis.MinOperations

end -- Aegis.MinOperations.Helper

/-!
# Specifications of `Aegis.MinOperations.min_operations`

LeetCode problem `apply-operations-to-make-sum-of-array-greater-than-or-equal-to-k`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.MinOperations

  def operations_values (k : ℤ) : Set ℤ :=
    { r | ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k ≤ a * b ∧ a + b - 2 = r }

  def IsLeastSqrtCeil (k s : ℤ) : Prop :=
    0 < s ∧ k ≤ s * s ∧ ∀ t : ℤ, 0 < t → k ≤ t * t → s ≤ t

  def IsGreatestSqrtFloor (k s : ℤ) : Prop :=
    0 ≤ s ∧ s * s ≤ k ∧ ∀ t : ℤ, 0 ≤ t → t * t ≤ k → t ≤ s

  /-- The function returns a result r (it does not fail), and r = min { a + b - 2 | a and b are positive integers and a * b >= k }.
    Preconditions: 1 <= k <= 100000 (k is the value of the parameter k). -/
  theorem spec_1 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64,
        Aegis.MinOperations.min_operations k = ok r ∧
          IsLeast (operations_values k.val) r.val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64,
          Aegis.MinOperations.min_operations k = ok r ∧
            IsLeast (operations_values k.val) r.val) := by
    sorry

  /-- For every k with 1 <= k <= 100000, the function returns a result r; it does not fail (no overflow, out-of-bounds, panic, or other run-time failure).
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_2 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) :
      ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000), ∃ r : Std.I64, Aegis.MinOperations.min_operations k = ok r) := by
    sorry

  /-- Whenever the function returns a result r on input k, 0 <= r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_3 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), 0 ≤ r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, (r + 2) * (r + 2) >= 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_4 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      (r.val + 2) * (r.val + 2) ≥ 4 * k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), (r.val + 2) * (r.val + 2) ≥ 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, if r > 0 then (r + 1) * (r + 1) < 4 * k.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_5 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0) :
      (r.val + 1) * (r.val + 1) < 4 * k.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (hr0 : r.val > 0), (r.val + 1) * (r.val + 1) < 4 * k.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, r = 0 if and only if k = 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_6 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val = 0 ↔ k.val = 1 := by
    constructor
    · intro h0
      by_contra hne
      have hk2' : 2 ≤ k.val := by omega
      have := Aegis.MinOperations.min_operations_ge_one k hk2' hk2 r hr
      omega
    · intro h1
      exact Aegis.MinOperations.min_operations_one k h1 r hr

  theorem spec_6_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val = 0 ↔ k.val = 1) := by
    sorry

  /-- Whenever the function returns a result r on input k, r <= k - 1.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_7 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      r.val ≤ k.val - 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), r.val ≤ k.val - 1) := by
    sorry

  /-- Let s be the least positive integer such that s * s >= k. Whenever the function returns a result r on input k, r <= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_8 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsLeastSqrtCeil k.val s) :
      r.val ≤ 2 * s - 2 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsLeastSqrtCeil k.val s), r.val ≤ 2 * s - 2) := by
    sorry

  /-- Let s be the greatest integer such that 0 <= s and s * s <= k. Whenever the function returns a result r on input k, r >= 2 * s - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_9 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
      (hs : IsGreatestSqrtFloor k.val s) :
      r.val ≥ 2 * s - 2 := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r) (s : ℤ)
        (hs : IsGreatestSqrtFloor k.val s), r.val ≥ 2 * s - 2) := by
    sorry

  /-- Whenever the function returns a result r on input k, there exist positive integers a and b such that a * b >= k and a + b - 2 = r.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_10 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ k.val ≤ a * b ∧ a + b - 2 = r.val) := by
    sorry

  /-- Whenever the function returns a result r on input k, for every pair of positive integers a and b with a * b >= k, we have r <= a + b - 2.
    Preconditions: 1 <= k <= 100000. -/
  theorem spec_11 (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r) :
      ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2 := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (k : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 100000) (r : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r), ∀ a b : ℤ, 1 ≤ a → 1 ≤ b → k.val ≤ a * b → r.val ≤ a + b - 2) := by
    sorry

  /-- If min_operations(k1) returns r1 and min_operations(k2) returns r2, then r1 <= r2.
    Preconditions: 1 <= k1 <= k2 <= 100000. -/
  theorem spec_12 (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
      (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
      (hr2 : Aegis.MinOperations.min_operations k2 = ok r2) :
      r1.val ≤ r2.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (k1 k2 : Std.I64) (hk1 : 1 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2 : k2.val ≤ 100000) (r1 r2 : Std.I64)
        (hr1 : Aegis.MinOperations.min_operations k1 = ok r1)
        (hr2 : Aegis.MinOperations.min_operations k2 = ok r2), r1.val ≤ r2.val) := by
    sorry

  /-- If min_operations(k) returns r and min_operations(k + 1) returns r', then r <= r' <= r + 1.
    Preconditions: 1 <= k < 100000. -/
  theorem spec_13 (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
      (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
      (hr : Aegis.MinOperations.min_operations k = ok r)
      (hr' : Aegis.MinOperations.min_operations k' = ok r') :
      r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (k k' : Std.I64) (hk1 : 1 ≤ k.val) (hk2 : k.val < 100000)
        (hsucc : k'.val = k.val + 1) (r r' : Std.I64)
        (hr : Aegis.MinOperations.min_operations k = ok r)
        (hr' : Aegis.MinOperations.min_operations k' = ok r'), r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
    sorry

  end AegisSpec.MinOperations
