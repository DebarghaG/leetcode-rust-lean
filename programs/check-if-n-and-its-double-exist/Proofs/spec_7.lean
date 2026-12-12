import Aegis.CheckIfExist.Code.Funs

/-
Proof of `spec_7` (check-if-n-and-its-double-exist).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfExist.Dev.CheckIfExist

/-!
# Helper lemmas about `Aegis.CheckIfExist.check_if_exist`

We characterise the two nested `loop`s computing the "does a double pair exist"
predicate and prove the function always returns `ok` and that `ok true`
corresponds to a double pair.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.CheckIfExist

namespace Aegis.CheckIfExistDev

/-- One-step unfolding equation for the Aeneas `loop` combinator. -/
theorem loop_eq {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = (f a) >>= fun r =>
      match r with
      | ControlFlow.cont x => loop f x
      | ControlFlow.done x => ok x := by
  rw [loop]
  rfl

/-- In-bounds value of `Slice.index_usize`. -/
theorem index_usize_eq {α : Type} (arr : Slice α) (i : Std.Usize)
    (h : (i : Nat) < arr.val.length) :
    Slice.index_usize arr i = ok (arr.val[(i : Nat)]'h) := by
  unfold Slice.index_usize
  norm_num [List.getElem?_eq_getElem h]

/-- The underlying value of a `Std.Usize` built from a natural number. -/
theorem usize_val_mk (k : Nat) :
    ((k : Nat)#uscalar : Std.Usize).val = k % 2 ^ System.Platform.numBits := by
  rfl

/-- `ok` is the monadic `pure`. -/
theorem ok_eq_pure {α : Type} (x : α) : (ok x : Result α) = pure x := rfl

/-- Left-identity monad law stated with `ok`. -/
theorem ok_bind {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x := by
  rw [ok_eq_pure]; exact LawfulMonad.pure_bind x f

/-- `ok` bind in raw `>>=` notation. -/
theorem ok_bind_result {α β : Type} (x : α) (f : α → Result β) :
    (ok x) >>= f = f x := by
  rw [ok_eq_pure]; exact LawfulMonad.pure_bind x f

/-- `check_bounds` for `Usize` is `true` when the value is below `2 ^ numBits`. -/
theorem check_bounds_true (x : ℕ) (h : x ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.check_bounds UScalarTy.Usize x = true := by
  unfold UScalar.check_bounds
  show decide (x < 2 ^ UScalarTy.Usize.numBits) = true
  have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
  rw [hcm] at h
  have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hnum]
  have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  simp only [decide_eq_true_eq]
  have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
  omega

/-- The bound `x < 2 ^ numBits` following from `x ≤ cMax`. -/
theorem lt_two_pow_of_le_cMax (x : ℕ) (h : x ≤ UScalar.cMax UScalarTy.Usize) :
    x < 2 ^ UScalarTy.Usize.numBits := by
  have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
  rw [hcm] at h
  have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hnum]
  have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
  omega

/-- `tryMk` of an in-range value reduces to `ok` of `ofNatCore`. -/
theorem tryMk_in_range (x : ℕ) (h : x ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.tryMk UScalarTy.Usize x =
      ok (UScalar.ofNatCore x (lt_two_pow_of_le_cMax x h)) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos (check_bounds_true x h)]
  rfl

/-- The successor of a `Usize` in range, as a `Result`, with its value. -/
theorem usize_succ_ok (j : Std.Usize) (h : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (j + 1#usize : Result (Std.Usize)) =
      ok (UScalar.ofNatCore (j.val + 1) (lt_two_pow_of_le_cMax (j.val + 1) h)) := by
  show UScalar.add j (1#usize) = _
  show UScalar.tryMk UScalarTy.Usize (j.val + 1) = _
  exact tryMk_in_range (j.val + 1) h

/-- The underlying value of the `ofNatCore` successor is `j.val + 1`. -/
theorem ofNatCore_succ_val (j : Std.Usize) (h : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (UScalar.ofNatCore (j.val + 1) (lt_two_pow_of_le_cMax (j.val + 1) h)).val = j.val + 1 := by
  unfold UScalar.ofNatCore UScalar.val
  rfl

/-- `check_bounds` for `I64` is `true` for values in the signed 64-bit range. -/
theorem check_bounds_I64_true (z : ℤ) (h : -(2 ^ 63) ≤ z ∧ z ≤ 2 ^ 63 - 1) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  simp only [hnum]
  simp only [decide_eq_true_eq]
  omega

/-- `tryMk` of an in-range `I64` value reduces to `ok` of `ofInt`. -/
theorem tryMk_I64_in_range (z : ℤ)
    (h1 : -(2 ^ 63) ≤ z) (h2 : z ≤ 2 ^ 63 - 1) :
    Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 z =
      ok (Aeneas.Std.IScalar.ofInt z (by
        have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := rfl
        have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
        exact ⟨by rw [hmin]; exact h1, by rw [hmax]; exact h2⟩)) := by
  have hbound : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true :=
    check_bounds_I64_true z ⟨h1, h2⟩
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos hbound]
  rfl

/-- The product `2#i64 * x` as a `tryMk` of the integer product. -/
theorem two_mul_eq_tryMk (x : Std.I64) :
    (2#i64 * x : Result (IScalar Aeneas.Std.IScalarTy.I64)) =
      Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (2 * x.val) := by
  unfold HMul.hMul Aeneas.Std.instHMulIScalarResult Aeneas.Std.IScalar.mul
  rfl

/-- Value function: the integer value of a slice at index `k` (junk if out of bounds). -/
def vals (arr : Slice Std.I64) (k : Nat) : ℤ :=
  if h : k < arr.val.length then (arr.val[k]'h).val else 0

/-- Predicate computed by the inner loop: starting scan at index `j`,
    with accumulator `found`, is there a double pair for index `i`? -/
def InnerP (arr : Slice Std.I64) (n i j : Nat) (found : Bool) : Prop :=
  found = true ∨ ∃ k, j ≤ k ∧ k < n ∧ k ≠ i ∧ vals arr i = 2 * vals arr k

/-- Predicate computed by the outer loop: is there any double pair? -/
def OuterP (arr : Slice Std.I64) (n : Nat) : Prop :=
  ∃ i, ∃ j, i ≠ j ∧ j < n ∧ vals arr i = 2 * vals arr j

/-- Value of `vals` at an in-bounds index. -/
theorem vals_eq (arr : Slice Std.I64) (k : Nat) (h : k < arr.val.length) :
    vals arr k = (arr.val[k]'h).val := by
  unfold vals; rw [dif_pos h]

/-- One-step reduction of the inner loop body when `j < n`, `found = false`,
    and `i ≠ j`. -/
theorem body_step_ne (arr : Slice Std.I64) (n i j : Std.Usize) (hjn : j < n)
    (hiub : i.val < arr.val.length) (hjub : j.val < arr.val.length)
    (hjb : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hij : (i != j) = true)
    (hjlb : -1000 ≤ (arr.val[(j : Nat)]'hjub).val ∧
      (arr.val[(j : Nat)]'hjub).val ≤ 1000) :
    check_if_exist_loop0_loop0.body arr n i false j =
      ok (cont ((decide ((arr.val[(i : Nat)]'hiub).val
          = 2 * (arr.val[(j : Nat)]'hjub).val)),
        UScalar.ofNatCore (j.val + 1) (lt_two_pow_of_le_cMax (j.val + 1) hjb))) := by
  unfold check_if_exist_loop0_loop0.body
  rw [if_pos hjn, if_neg (by simp), if_pos hij, index_usize_eq arr i hiub,
    index_usize_eq arr j hjub]
  rw [usize_succ_ok j hjb]
  -- reduce the ok-binds in the inner block
  simp only [ok_bind]
  -- reduce the multiplication
  rw [two_mul_eq_tryMk]
  -- reduce tryMk to ok of ofInt
  have htr : Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
      (2 * (arr.val[(j : Nat)]'hjub).val) =
      ok (Aeneas.Std.IScalar.ofInt (2 * (arr.val[(j : Nat)]'hjub).val)
        (by
          have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := rfl
          have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
          refine ⟨?_, ?_⟩
          · rw [hmin]; omega
          · rw [hmax]; omega)) := tryMk_I64_in_range _ (by omega) (by omega)
  rw [htr]
  rw [ok_bind]
  -- the condition is an I64 equality; convert to the ℤ decide
  by_cases hc : (arr.val[(i : Nat)]'hiub).val = 2 * (arr.val[(j : Nat)]'hjub).val
  · have hI64 : (arr.val[(i : Nat)]'hiub) =
        Aeneas.Std.IScalar.ofInt (2 * (arr.val[(j : Nat)]'hjub).val)
          (by
            have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            refine ⟨?_, ?_⟩
            · rw [hmin]; omega
            · rw [hmax]; omega) := by
      apply Aeneas.Std.IScalar.val_eq_imp_iff.mpr
      simpa using hc
    rw [if_pos hI64, ok_bind, decide_eq_true_eq.mpr hc]
  · have hI64 : ¬ ((arr.val[(i : Nat)]'hiub) =
        Aeneas.Std.IScalar.ofInt (2 * (arr.val[(j : Nat)]'hjub).val)
          (by
            have hmin : Aeneas.Std.IScalar.cMin Aeneas.Std.IScalarTy.I64 = -(2 ^ 63) := rfl
            have hmax : Aeneas.Std.IScalar.cMax Aeneas.Std.IScalarTy.I64 = 2 ^ 63 - 1 := rfl
            refine ⟨?_, ?_⟩
            · rw [hmin]; omega
            · rw [hmax]; omega)) := by
      intro h
      apply hc
      have := congrArg Aeneas.Std.IScalar.val h
      simpa using this
    rw [if_neg hI64, ok_bind, decide_eq_false_iff_not.mpr hc]

/-- One-step reduction of the inner loop body when `j < n`, `found = false`,
    and `i = j`. -/
theorem body_step_eq (arr : Slice Std.I64) (n i j : Std.Usize) (hjn : j < n)
    (hiub : i.val < arr.val.length)
    (hjb : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hij : ¬ (i != j) = true) :
    check_if_exist_loop0_loop0.body arr n i false j =
      ok (cont (false, UScalar.ofNatCore (j.val + 1)
        (lt_two_pow_of_le_cMax (j.val + 1) hjb))) := by
  unfold check_if_exist_loop0_loop0.body
  rw [if_pos hjn, if_neg (by simp), if_neg hij, usize_succ_ok j hjb]
  simp only [ok_bind]

/-- Characterization of the inner loop. -/
theorem inner_spec (arr : Slice Std.I64) (n : Std.Usize) (found : Bool)
    (i j : Std.Usize) (hi : i.val < n.val) (hn : n.val = arr.val.length)
    (hjb : ∀ (k : Nat), k < n.val → k + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hjlb : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ b : Bool, check_if_exist_loop0_loop0 arr n found i j = ok b ∧
      (b = true ↔ InnerP arr n.val i.val j.val found) := by
  -- strong induction on n - j, generalizing `found` and `j`
  suffices H : ∀ m, ∀ (found : Bool), ∀ (j : Std.Usize), n.val - j.val = m →
      ∃ b : Bool, check_if_exist_loop0_loop0 arr n found i j = ok b ∧
        (b = true ↔ InnerP arr n.val i.val j.val found) by
    exact H _ found j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro found j hm
    -- unfold the loop once
    have hstep : check_if_exist_loop0_loop0 arr n found i j =
        ((check_if_exist_loop0_loop0.body arr n i found j) >>= fun r =>
          match r with
          | ControlFlow.cont x => loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2) x
          | ControlFlow.done x => ok x) := by
      conv_lhs => rw [show check_if_exist_loop0_loop0 arr n found i j
        = loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2) (found, j)
        from rfl]
      rw [loop_eq]
      congr 1
      funext r
      cases r <;> rfl
    rw [hstep]
    by_cases hjn : (j : Std.Usize) < n
    · -- in bounds case
      have hjv : j.val < n.val := hjn
      by_cases hfnd : found = true
      · -- found already true: returns ok (done true)
        have hbody : check_if_exist_loop0_loop0.body arr n i found j = ok (done true) := by
          unfold check_if_exist_loop0_loop0.body
          rw [if_pos hjn, if_pos hfnd, hfnd]
        rw [hbody, bind_tc_ok]
        refine ⟨true, rfl, ?_⟩
        constructor
        · intro _; exact Or.inl hfnd
        · intro _; rfl
      · -- found false
        have hfnd' : found = false := by
          cases found <;> simp_all
        rw [hfnd']
        -- the accumulator after this iteration
        by_cases hij : (i : Std.Usize) != j
        · -- i != j : do the index check
          have hiub : i.val < arr.val.length := by rw [← hn]; exact hi
          have hjub : j.val < arr.val.length := by rw [← hn]; exact hjv
          have hjb' : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize := hjb j.val hjv
          have hjlb' : -1000 ≤ (arr.val[(j : Nat)]'hjub).val ∧
              (arr.val[(j : Nat)]'hjub).val ≤ 1000 := hjlb j.val hjub
          have hjb'' : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize := hjb j.val hjv
          have hijne : j.val ≠ i.val := by
            have hne : (i : Std.Usize) ≠ j := by simpa using hij
            intro hc
            exact hne ((UScalar.val_eq_imp_iff.mpr hc).symm)
          have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
          have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
          have hmod : (j.val + 1) % 2 ^ System.Platform.numBits = j.val + 1 := by
            have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
            rw [hcm] at hjb''
            have hlt : j.val + 1 < 2 ^ System.Platform.numBits := by omega
            exact Nat.mod_eq_of_lt hlt
          -- the value the accumulator takes after this iteration
          set dp : Bool :=
            (decide ((arr.val[(i : Nat)]'hiub).val =
              2 * (arr.val[(j : Nat)]'hjub).val)) with hdp
          -- reduce the whole one-step computation to the recursive call
          have hcall : ((check_if_exist_loop0_loop0.body arr n i false j) >>= fun r =>
              match r with
              | ControlFlow.cont x => loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2) x
              | ControlFlow.done x => ok x)
              = check_if_exist_loop0_loop0 arr n dp i ((j.val + 1 : Nat)#uscalar) := by
            rw [body_step_ne arr n i j hjn hiub hjub hjb' hij hjlb']
            rw [ok_bind_result]
            show loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2)
              (decide ((arr.val[(i : Nat)]'hiub).val =
                2 * (arr.val[(j : Nat)]'hjub).val),
                UScalar.ofNatCore (j.val + 1) (lt_two_pow_of_le_cMax (j.val + 1) hjb'))
              = loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2)
                (dp, ((j.val + 1 : Nat)#uscalar))
            congr 1
            refine Prod.ext rfl (UScalar.val_eq_imp_iff.mpr ?_)
            have hL : (UScalar.ofNatCore (j.val + 1)
                (lt_two_pow_of_le_cMax (j.val + 1) hjb')).val = j.val + 1 :=
              ofNatCore_succ_val _ hjb'
            rw [hL, usize_val_mk, hmod]
          have hjsucc : (((j.val + 1 : Nat)#uscalar) : Std.Usize).val = j.val + 1 := by
            rw [usize_val_mk, hmod]
          rw [hcall]
          obtain ⟨b, hb, hiff⟩ := ih (n.val - (((j.val + 1 : Nat)#uscalar) : Std.Usize).val)
            (by rw [hjsucc]; omega) dp ((j.val + 1 : Nat)#uscalar) rfl
          refine ⟨b, hb, ?_⟩
          rw [hiff]
          -- the k = j step gives exactly `dp = true`
          have hstepj : dp = true ↔
              (j.val ≤ j.val ∧ j.val < n.val ∧ j.val ≠ i.val ∧ vals arr i.val
                = 2 * vals arr j.val) := by
            rw [hdp, decide_eq_true_eq]
            have hvi : vals arr i.val = (arr.val[(i : Nat)]'hiub).val :=
              vals_eq arr i.val hiub
            have hvj : vals arr j.val = (arr.val[(j : Nat)]'hjub).val :=
              vals_eq arr j.val hjub
            rw [hvi, hvj]
            constructor
            · intro h; exact ⟨le_refl _, hjv, hijne, h⟩
            · intro h; exact h.2.2.2
          constructor
          · intro h
            rcases h with h | ⟨k, hk1, hk2, hk3, hk4⟩
            · -- dp = true: the pair is at index j
              exact Or.inr ⟨j.val, le_refl _, hjv, hijne, (hstepj.mp h).2.2.2⟩
            · -- k ≥ j+1, so recursive hit
              exact Or.inr ⟨k, by omega, hk2, hk3, hk4⟩
          · intro h
            rcases h with h | ⟨k, hk1, hk2, hk3, hk4⟩
            · exact absurd h (by simp)
            · -- k ≥ j: either k = j (→ dp) or k > j (→ recursive)
              by_cases hkj : k = j.val
              · subst hkj
                exact Or.inl (hstepj.mpr ⟨le_refl _, hjv, hijne, hk4⟩)
              · exact Or.inr ⟨k, by omega, hk2, hk3, hk4⟩
        · -- i == j
          have hiub : i.val < arr.val.length := by rw [← hn]; exact hi
          have hjb'' : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize := hjb j.val hjv
          have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
          have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
          have hmod : (j.val + 1) % 2 ^ System.Platform.numBits = j.val + 1 := by
            have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
            rw [hcm] at hjb''
            have hlt : j.val + 1 < 2 ^ System.Platform.numBits := by omega
            exact Nat.mod_eq_of_lt hlt
          -- the accumulator stays `false`
          have hcall : ((check_if_exist_loop0_loop0.body arr n i false j) >>= fun r =>
              match r with
              | ControlFlow.cont x => loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2) x
              | ControlFlow.done x => ok x)
              = check_if_exist_loop0_loop0 arr n false i ((j.val + 1 : Nat)#uscalar) := by
            rw [body_step_eq arr n i j hjn hiub hjb'' hij]
            rw [ok_bind_result]
            show loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2)
              (false, UScalar.ofNatCore (j.val + 1)
                (lt_two_pow_of_le_cMax (j.val + 1) hjb''))
              = loop (fun s => check_if_exist_loop0_loop0.body arr n i s.1 s.2)
                (false, ((j.val + 1 : Nat)#uscalar))
            congr 1
            refine Prod.ext rfl (UScalar.val_eq_imp_iff.mpr ?_)
            have hL : (UScalar.ofNatCore (j.val + 1)
                (lt_two_pow_of_le_cMax (j.val + 1) hjb'')).val = j.val + 1 :=
              ofNatCore_succ_val _ hjb''
            rw [hL, usize_val_mk, hmod]
          have hjsucc2 : (((j.val + 1 : Nat)#uscalar) : Std.Usize).val = j.val + 1 := by
            rw [usize_val_mk, hmod]
          rw [hcall]
          obtain ⟨b, hb, hiff⟩ := ih (n.val - (((j.val + 1 : Nat)#uscalar) : Std.Usize).val)
            (by rw [hjsucc2]; omega) false ((j.val + 1 : Nat)#uscalar) rfl
          refine ⟨b, hb, ?_⟩
          rw [hiff]
          -- predicate equivalence: InnerP (j+1) false ↔ InnerP j false
          constructor
          · intro h
            rcases h with h | ⟨k, hk1, hk2, hk3, hk4⟩
            · exact Or.inl h
            · exact Or.inr ⟨k, by omega, hk2, hk3, hk4⟩
          · intro h
            rcases h with h | ⟨k, hk1, hk2, hk3, hk4⟩
            · exact absurd h (by simp)
            · -- k ≥ j; if k = j then k = i (since i = j here), excluded by k ≠ i
              have hijs : i.val = j.val := by
                simpa [ne_eq, Bool.not_eq_true] using hij
              by_cases hkj : k = j.val
              · subst hkj
                exact absurd hijs.symm hk3
              · exact Or.inr ⟨k, by omega, hk2, hk3, hk4⟩
    · -- out of bounds: returns ok (done found)
      simp only [check_if_exist_loop0_loop0.body, hjn, if_false]
      rw [bind_tc_ok]
      refine ⟨found, rfl, ?_⟩
      have hno : ¬ ∃ k, j.val ≤ k ∧ k < n.val ∧ k ≠ i.val ∧ vals arr i.val = 2 * vals arr k := by
        rintro ⟨k, hk1, hk2, _, _⟩
        have hjn' : ¬ (j.val < n.val) := fun h => hjn (by exact h)
        omega
      constructor
      · intro h; exact Or.inl h
      · intro h; exact Or.elim h id (fun h => absurd h hno)

/-- Predicate computed by the outer loop: starting the scan at index `i`,
    with accumulator `found`, is there any double pair among indices `[i, n)`? -/
def OuterScan (arr : Slice Std.I64) (n i : Nat) (found : Bool) : Prop :=
  found = true ∨ ∃ k, i ≤ k ∧ k < n ∧
    (∃ m, m ≠ k ∧ m < n ∧ vals arr k = 2 * vals arr m)

/-- One-step reduction of the outer loop body when `i < n` and `found = false`. -/
theorem outer_body_step (arr : Slice Std.I64) (n i : Std.Usize) (hjn : i < n)
    (hiub : i.val < arr.val.length)
    (hjb : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    check_if_exist_loop0.body arr n false i =
      check_if_exist_loop0_loop0 arr n false i 0#usize >>= fun found1 =>
        ok (cont (found1, UScalar.ofNatCore (i.val + 1)
          (lt_two_pow_of_le_cMax (i.val + 1) hjb))) := by
  unfold check_if_exist_loop0.body
  rw [if_pos hjn, if_neg (by simp)]
  rw [usize_succ_ok i hjb]
  simp only [ok_bind]
  rfl

/-- Characterization of the outer loop. -/
theorem outer_spec (arr : Slice Std.I64) (n : Std.Usize) (found : Bool)
    (i : Std.Usize) (hi : i.val < n.val) (hn : n.val = arr.val.length)
    (hjb : ∀ (k : Nat), k < n.val → k + 1 ≤ UScalar.cMax UScalarTy.Usize)
    (hjlb : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ b : Bool, check_if_exist_loop0 arr n found i = ok b ∧
      (b = true ↔ OuterScan arr n.val i.val found) := by
  -- strong induction on n - i, generalizing `found` and `i`
  suffices H : ∀ m, ∀ (found : Bool), ∀ (i : Std.Usize), n.val - i.val = m →
      ∃ b : Bool, check_if_exist_loop0 arr n found i = ok b ∧
        (b = true ↔ OuterScan arr n.val i.val found) by
    exact H _ found i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro found i hm
    -- unfold the loop once
    have hstep : check_if_exist_loop0 arr n found i =
        ((check_if_exist_loop0.body arr n found i) >>= fun r =>
          match r with
          | ControlFlow.cont x => loop (fun s => check_if_exist_loop0.body arr n s.1 s.2) x
          | ControlFlow.done x => ok x) := by
      conv_lhs => rw [show check_if_exist_loop0 arr n found i
        = loop (fun s => check_if_exist_loop0.body arr n s.1 s.2) (found, i)
        from rfl]
      rw [loop_eq]
      congr 1
      funext r
      cases r <;> rfl
    rw [hstep]
    by_cases hin : (i : Std.Usize) < n
    · -- in bounds case
      have hiv : i.val < n.val := hin
      have hiub : i.val < arr.val.length := by rw [← hn]; exact hiv
      have hjb' : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := hjb i.val hiv
      by_cases hfnd : found = true
      · -- found already true: returns ok (done true)
        have hbody : check_if_exist_loop0.body arr n found i = ok (done true) := by
          unfold check_if_exist_loop0.body
          rw [if_pos hin, if_pos hfnd, hfnd]
        rw [hbody, bind_tc_ok]
        refine ⟨true, rfl, ?_⟩
        constructor
        · intro _; exact Or.inl hfnd
        · intro _; rfl
      · -- found false
        have hfnd' : found = false := by cases found <;> simp_all
        rw [hfnd']
        rw [outer_body_step arr n i hin hiub hjb']
        -- the inner loop at index i: checks whether index `i` is a double
        obtain ⟨binn, hbinn, hbinn_iff⟩ :=
          inner_spec arr n false i 0#usize (by simpa using hiv) hn
            (fun k hk => hjb k hk) hjlb
        -- the value of i+1 as a Usize
        have hmod : (i.val + 1) % 2 ^ System.Platform.numBits = i.val + 1 := by
          have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
          rw [hcm] at hjb'
          have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
          have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
          have hlt : i.val + 1 < 2 ^ System.Platform.numBits := by omega
          exact Nat.mod_eq_of_lt hlt
        have hisucc : (((i.val + 1 : Nat)#uscalar) : Std.Usize).val = i.val + 1 := by
          rw [usize_val_mk, hmod]
        -- reduce the whole nested bind to the recursive call at index i+1
        rw [hbinn]
        rw [ok_bind_result, ok_bind_result]
        -- the goal LHS reduces definitionally to the recursive call at index i+1
        obtain ⟨b, hb, hbiff⟩ := ih (n.val - (((i.val + 1 : Nat)#uscalar) : Std.Usize).val)
          (by rw [hisucc]; omega) binn ((i.val + 1 : Nat)#uscalar) rfl
        -- the Usize argument of the recursive call
        have hidx : UScalar.ofNatCore (i.val + 1) (lt_two_pow_of_le_cMax (i.val + 1) hjb')
            = ((i.val + 1 : Nat)#uscalar) := by
          apply UScalar.val_eq_imp_iff.mpr
          rw [ofNatCore_succ_val _ hjb', usize_val_mk, hmod]
        refine ⟨b, ?_, ?_⟩
        · show check_if_exist_loop0 arr n binn (UScalar.ofNatCore (i.val + 1)
              (lt_two_pow_of_le_cMax (i.val + 1) hjb')) = ok b
          rw [hidx]; exact hb
        · rw [hbiff, hisucc]
          -- `binn = true` means index `i` is a double
          have hbinn_iff' : binn = true ↔
              ∃ k, k < n.val ∧ k ≠ i.val ∧ vals arr i.val = 2 * vals arr k := by
            rw [hbinn_iff]
            constructor
            · rintro (h | ⟨k, hk1, hk2, hk3, hk4⟩)
              · exact absurd h (by simp)
              · exact ⟨k, hk2, hk3, hk4⟩
            · rintro ⟨k, hk2, hk3, hk4⟩
              exact Or.inr ⟨k, Nat.zero_le _, hk2, hk3, hk4⟩
          constructor
          · -- forward: OuterScan (i+1) binn → OuterScan i false
            intro h
            rcases h with h | ⟨k, hk1, hk2, hk3, hk4⟩
            · -- binn = true ⇒ index i is a double ⇒ k = i case
              obtain ⟨k', hk'1, hk'2, hk'3⟩ := hbinn_iff'.mp h
              exact Or.inr ⟨i.val, le_refl _, hiv, k', hk'2, hk'1, hk'3⟩
            · exact Or.inr ⟨k, by omega, hk2, hk3, hk4⟩
          · -- backward: OuterScan i false → OuterScan (i+1) bnn
            intro h
            rcases h with h | ⟨k, hk1, hk2, hk3⟩
            · exact absurd h (by simp)
            · by_cases hki : k = i.val
              · subst hki
                obtain ⟨m, hm1, hm2, hm3⟩ := hk3
                have hbtrue : binn = true :=
                  hbinn_iff'.mpr ⟨m, hm2, hm1, hm3⟩
                exact Or.inl hbtrue
              · exact Or.inr ⟨k, by omega, hk2, hk3⟩
    · -- out of bounds: returns ok (done found)
      simp only [check_if_exist_loop0.body, hin, if_false]
      rw [bind_tc_ok]
      refine ⟨found, rfl, ?_⟩
      have hno : ¬ ∃ k, i.val ≤ k ∧ k < n.val ∧
          (∃ m, m ≠ k ∧ m < n.val ∧ vals arr k = 2 * vals arr m) := by
        rintro ⟨k, hk1, hk2, _⟩
        have hjn' : ¬ (i.val < n.val) := fun h => hin (by exact h)
        omega
      constructor
      · intro h; exact Or.inl h
      · intro h; exact Or.elim h id (fun h => absurd h hno)

/-- `check_if_exist` unfolds to the outer loop at index `0`, accumulator `false`. -/
theorem check_if_exist_eq (arr : Slice Std.I64) :
    check_if_exist arr = check_if_exist_loop0 arr (Slice.len arr) false 0#usize := rfl

/-- `OuterScan arr n 0 false` characterises the double-pair predicate. -/
theorem outerScan_zero_iff (arr : Slice Std.I64)
    (hlen : arr.val.length = arr.val.length) :
    (OuterScan arr (Slice.len arr).val 0 false) ↔
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ vals arr i = 2 * vals arr j := by
  unfold OuterScan
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨k, hk1, hk2, m, hm1, hm2, hm3⟩
    have hkn : k < arr.val.length := by simpa [Slice.len] using hk2
    have hmn : m < arr.val.length := by simpa [Slice.len] using hm2
    exact ⟨k, hkn, m, hmn, hm1.symm, hm3⟩
  · rintro ⟨i, hi, j, hj, hij, heq⟩
    have hni : i < (Slice.len arr).val := by simpa [Slice.len] using hi
    have hnj : j < (Slice.len arr).val := by simpa [Slice.len] using hj
    exact ⟨i, Nat.zero_le _, hni, j, hij.symm, hnj, heq⟩

end Aegis.CheckIfExistDev

end -- Aegis.CheckIfExist.Dev.CheckIfExist

/-!
# Specifications of `Aegis.CheckIfExist.check_if_exist`

LeetCode problem `check-if-n-and-its-double-exist`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

namespace AegisSpec.CheckIfExist

def contents (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

def HasDoublePair (arr : Slice Std.I64) : Prop :=
  ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
    i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val

def IsPermIndex (n : Nat) (p : Nat → Nat) : Prop :=
  (∀ k, k < n → p k < n) ∧
    (∀ k₁ k₂, k₁ < n → k₂ < n → p k₁ = p k₂ → k₁ = k₂)

def permutedContents (arr : Slice Std.I64) (p : Nat → Nat)
    (hp : ∀ k, k < arr.val.length → p k < arr.val.length) : List ℤ :=
  List.ofFn (fun k : Fin arr.val.length => (arr.val[p k.1]'(hp k.1 k.2)).val)

/-- Whenever check_if_exist returns a result r, r = true if and only if there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, and arr[i] = 2 * arr[j] as mathematical integers. If no such pair of indices exists, then r = false.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_1 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r) :
    (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false) := by
  have hn : (Slice.len arr).val = arr.val.length := rfl
  have hjlb : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000 := hbounds
  have hjb : ∀ (k : Nat), k < (Slice.len arr).val → k + 1 ≤ UScalar.cMax UScalarTy.Usize := by
    intro k hk
    have hk' : k < arr.val.length := by rw [hn] at hk; exact hk
    have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
    have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
    have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
    rw [hcm]; omega
  have hiv : (0#usize : Std.Usize).val < (Slice.len arr).val := by
    have : (0#usize : Std.Usize).val = 0 := rfl
    rw [this, hn]; omega
  obtain ⟨b, hb, hbiff⟩ := Aegis.CheckIfExistDev.outer_spec arr (Slice.len arr) false 0#usize
    hiv hn hjb hjlb
  -- `check_if_exist arr = ok b`, so `r = b`
  have hrb : r = b := by
    have h1 : (check_if_exist_loop0 arr (Slice.len arr) false 0#usize : Result Bool) = ok r :=
      (Aegis.CheckIfExistDev.check_if_exist_eq arr).trans hr
    have h2 : (ok r : Result Bool) = ok b := h1.symm.trans hb
    exact Result.ok.injEq.mp h2
  -- the double-pair equivalence
  have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  rw [h0] at hbiff
  have hpair : (b = true) ↔ HasDoublePair arr := by
    rw [hbiff, Aegis.CheckIfExistDev.outerScan_zero_iff arr rfl]
    constructor
    · rintro ⟨i, hi, j, hj, hij, heq⟩
      refine ⟨i, hi, j, hj, hij, ?_⟩
      rw [Aegis.CheckIfExistDev.vals_eq arr i hi, Aegis.CheckIfExistDev.vals_eq arr j hj] at heq
      exact heq
    · rintro ⟨i, hi, j, hj, hij, heq⟩
      refine ⟨i, hi, j, hj, hij, ?_⟩
      rw [Aegis.CheckIfExistDev.vals_eq arr i hi, Aegis.CheckIfExistDev.vals_eq arr j hj]
      exact heq
  refine ⟨?_, ?_⟩
  · rw [hrb]
    exact hpair
  · intro h
    rw [hrb]
    by_contra hne
    have hbtrue : b = true := by
      cases hb' : b with
      | true => rfl
      | false => exact absurd hb' hne
    exact h (hpair.mp hbtrue)

theorem spec_1_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r), (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false)) := by
  sorry

/-- For every arr satisfying the preconditions, the call check_if_exist arr returns a Bool result r and does not fail, panic, go out of bounds, or overflow.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_2 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ (r : Bool), check_if_exist arr = ok r := by
  have hn : (Slice.len arr).val = arr.val.length := rfl
  have hjlb : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000 := hbounds
  have hjb : ∀ (k : Nat), k < (Slice.len arr).val → k + 1 ≤ UScalar.cMax UScalarTy.Usize := by
    intro k hk
    have hk' : k < arr.val.length := by rw [hn] at hk; exact hk
    have hcm : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by rfl
    have hnum : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hpb : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
    have hpow : (2:ℕ)^32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpb
    rw [hcm]; omega
  have hiv : (0#usize : Std.Usize).val < (Slice.len arr).val := by
    have : (0#usize : Std.Usize).val = 0 := rfl
    rw [this, hn]; omega
  obtain ⟨r, hr, _⟩ := Aegis.CheckIfExistDev.outer_spec arr (Slice.len arr) false 0#usize
    hiv hn hjb hjlb
  exact ⟨r, Aegis.CheckIfExistDev.check_if_exist_eq arr |>.trans hr⟩

theorem spec_2_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), ∃ (r : Bool), check_if_exist arr = ok r) := by
  sorry

/-- Whenever check_if_exist returns true, there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, arr[i] is even, arr[j] = arr[i] / 2 using exact integer division, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_3 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- Whenever check_if_exist returns true, there exists an index j with 0 <= j < len(arr) such that -500 <= arr[j] <= 500 and there exists an index i with 0 <= i < len(arr), i != j, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_4 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- For every bijection p from {0, ..., len(arr)-1} to itself, let arr_p be the slice of length len(arr) defined by arr_p[k] = arr[p(k)] for every k with 0 <= k < len(arr). Then check_if_exist arr_p returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_5 (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1) :
    ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1), ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r) := by
  sorry

/-- Let neg be the slice of length len(arr) defined by neg[k] = -arr[k] for every k with 0 <= k < len(arr). Then check_if_exist neg returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_6 (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)) :
    ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)), ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r) := by
  sorry



/-- For every integer c with c >= 1 such that -1000 <= c * arr[k] <= 1000 for every k with 0 <= k < len(arr), let scaled_c be the slice defined by scaled_c[k] = c * arr[k]. Then check_if_exist scaled_c returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_7 (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)) :
    ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r := by
  -- length equality
  have hlen : scaled.val.length = arr.val.length := by
    have := congrArg List.length hscaled
    simpa [contents, List.length_map] using this
  -- element equality
  have hval : ∀ (k : Nat) (hk : k < arr.val.length),
      (scaled.val[k]'(by rw [hlen]; exact hk)).val = c * (arr.val[k]'hk).val := by
    intro k hk
    have hk2 : k < scaled.val.length := by rw [hlen]; exact hk
    -- both sides as lists at index k
    have key : (contents scaled)[k]'(by simp only [contents, List.length_map]; exact hk2) =
        ((contents arr).map (fun z => c * z))[k]'(by
        simp only [contents, List.length_map]; exact hk) :=
      List.getElem_of_eq hscaled _
    simp only [contents, List.getElem_map] at key
    simpa using key
  -- HasDoublePair equivalence
  have hcne : c ≠ 0 := by omega
  have hpair : HasDoublePair scaled ↔ HasDoublePair arr := by
    constructor
    · rintro ⟨i, hi, j, hj, hij, heq⟩
      have hi' : i < arr.val.length := by rw [← hlen]; exact hi
      have hj' : j < arr.val.length := by rw [← hlen]; exact hj
      refine ⟨i, hi', j, hj', hij, ?_⟩
      have e1 := hval i hi'
      have e2 := hval j hj'
      -- heq : scaled.val[i].val = 2 * scaled.val[j].val
      rw [e1, e2] at heq
      -- c * arr[i] = 2 * (c * arr[j]) = c * (2 * arr[j])
      have : c * (arr.val[i]'hi').val = c * (2 * (arr.val[j]'hj').val) := by
        ring_nf; ring_nf at heq; linarith
      exact mul_left_cancel₀ hcne this
    · rintro ⟨i, hi, j, hj, hij, heq⟩
      have hi' : i < scaled.val.length := by rw [hlen]; exact hi
      have hj' : j < scaled.val.length := by rw [hlen]; exact hj
      refine ⟨i, hi', j, hj', hij, ?_⟩
      have e1 := hval i hi
      have e2 := hval j hj
      rw [e1, e2]
      rw [heq]
      ring
  intro r
  -- both check_if_exist calls succeed
  obtain ⟨rs, hrs⟩ := spec_2 scaled (by rw [hlen]; exact hlen_lo) (by rw [hlen]; exact hlen_hi) (by
    intro k hk
    have hk' : k < arr.val.length := by rw [← hlen]; exact hk
    have := hfactor k hk'
    simpa [hval k hk'] using this)
  obtain ⟨ra, hra⟩ := spec_2 arr hlen_lo hlen_hi hbounds
  -- characterize
  have cs1 := spec_1 scaled (by rw [hlen]; exact hlen_lo) (by rw [hlen]; exact hlen_hi) (by
    intro k hk
    have hk' : k < arr.val.length := by rw [← hlen]; exact hk
    have := hfactor k hk'
    simpa [hval k hk'] using this) rs hrs
  have ca1 := spec_1 arr hlen_lo hlen_hi hbounds ra hra
  -- rs and ra agree, since HasDoublePair scaled ↔ HasDoublePair arr
  have hrs_ra : rs = ra := by
    have hst : (rs = true) ↔ HasDoublePair scaled := cs1.1
    have hat : (ra = true) ↔ HasDoublePair arr := ca1.1
    have key : (rs = true) ↔ (ra = true) := by
      rw [hst, hat]
      exact hpair
    cases rs <;> cases ra <;> simp_all
  -- both sides reduce to r = rs
  constructor
  · intro h
    have hrr : rs = r := by simpa using hrs.symm.trans h
    have hrr2 : r = ra := by rw [← hrr, hrs_ra]
    rw [hrr2]; exact hra
  · intro h
    have hrr : ra = r := by simpa using hra.symm.trans h
    have hrr2 : r = rs := by rw [← hrr, ← hrs_ra]
    rw [hrr2]; exact hrs

theorem spec_7_neg :
    ¬ (∀ (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)), ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r) := by
  sorry

/-- For every integer x with -1000 <= x <= 1000, let arr' be the slice of length len(arr)+1 obtained by appending x to arr. If check_if_exist arr returns true, then check_if_exist arr' returns true.
  Preconditions: len(arr) >= 2, len(arr) < 500, and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_8 (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]) :
    check_if_exist arr = ok true → check_if_exist arr' = ok true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]), check_if_exist arr = ok true → check_if_exist arr' = ok true) := by
  sorry

/-- For every index k with 0 <= k < len(arr), let arr_k be the slice of length len(arr)-1 obtained by deleting the element at position k. If check_if_exist arr returns false, then check_if_exist arr_k returns false.
  Preconditions: len(arr) >= 3 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_9 (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)) :
    check_if_exist arr = ok false → check_if_exist arrk = ok false := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)), check_if_exist arr = ok false → check_if_exist arrk = ok false) := by
  sorry

end AegisSpec.CheckIfExist
