import Aegis.CheckIfExist.Code.Funs

/-
Proof of `spec_3` (check-if-n-and-its-double-exist).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfExist.SpecHelpers

/-!
# Specification helpers for `Aegis.CheckIfExist.check_if_exist`

Low-level unfolding and arithmetic lemmas used to prove the safety
specifications of the compiled loop program.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.CheckIfExist

theorem ofIntCore_val (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h : Std.I64).val = x := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  show ((⟨(x % 2 ^ (64:Nat)).toNat, _⟩ : BitVec 64)).toInt = x
  unfold BitVec.toInt
  simp only [BitVec.toNat]
  have hlo : -2 ^ (63:Nat) ≤ x := by
    have he : IScalarTy.I64.numBits - 1 = 63 := rfl
    simpa [he] using h.1
  have hhi : x < 2 ^ (63:Nat) := by
    have he : IScalarTy.I64.numBits - 1 = 63 := rfl
    simpa [he] using h.2
  have hpow : (2:Nat) ^ 64 = 2 * 2 ^ 63 := by ring
  have hmnn : 0 ≤ x % 2 ^ (64:Nat) := Int.emod_nonneg x (by positivity)
  have hmlt : x % 2 ^ (64:Nat) < 2 ^ (64:Nat) := Int.emod_lt_of_pos x (by positivity)
  by_cases hx : 0 ≤ x
  · have hmod : x % 2 ^ (64:Nat) = x := Int.emod_eq_of_lt hx
      (by calc x < 2^(63:Nat) := hhi
          _ ≤ 2^(64:Nat) := by nlinarith [hpow])
    have htoNat : ((x % 2 ^ (64:Nat)).toNat : ℤ) = x := by rw [hmod]; exact Int.toNat_of_nonneg hx
    have hlt : (x % 2 ^ (64:Nat)).toNat < 2 ^ 63 := by
      have : ((x % 2 ^ (64:Nat)).toNat : ℤ) < (2 ^ 63 : ℤ) := by rw [htoNat]; exact hhi
      exact_mod_cast this
    rw [if_pos (by have : 2 * (x % 2 ^ (64:Nat)).toNat < 2 * 2 ^ 63 := by omega
                   rw [hpow]; exact this)]
    rw [htoNat]
  · push_neg at hx
    have hmod : x % 2 ^ (64:Nat) = x + 2 ^ (64:Nat) := by
      have hkey := Int.emod_add_ediv_mul x (2 ^ (64:Nat))
      have hdiv : x / 2 ^ (64:Nat) = -1 := by
        have h1 : -(2 ^ (64:Nat)) < x := by nlinarith [hlo]
        have h2 : x < 0 := hx
        omega
      omega
    have hge : 2 ^ 63 ≤ (x % 2 ^ (64:Nat)).toNat := by
      have hle : ((2:Nat)^63 : ℤ) ≤ (x % 2 ^ (64:Nat)) := by
        rw [hmod]; push_cast; nlinarith [hlo]
      have h2 : ((2:Nat)^63 : ℤ) ≤ ((x % 2 ^ (64:Nat)).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hmnn]; exact hle
      exact_mod_cast h2
    have hnotlt : ¬ (2 * (x % 2 ^ (64:Nat)).toNat < 2 ^ 64) := by
      rw [hpow]; omega
    rw [if_neg hnotlt]
    have htoNat : ((x % 2 ^ (64:Nat)).toNat : ℤ) = x + 2 ^ (64:Nat) := by
      rw [Int.toNat_of_nonneg hmnn, hmod]
    have : ((x % 2 ^ (64:Nat)).toNat : ℤ) - (2 ^ 64 : Nat) = x := by
      rw [htoNat]; push_cast; ring
    exact_mod_cast this

theorem mult_bounds (a : Std.I64) (hb : -1000 ≤ a.val ∧ a.val ≤ 1000) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val ∧ 2 * a.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have he : IScalarTy.I64.numBits - 1 = 63 := rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · nlinarith [hb.1]
  · nlinarith [hb.2]

theorem usize_ne_eq (i j : Std.Usize) : (i != j) = true ↔ (i:Nat) ≠ (j:Nat) := by
  have h1 : (i != j) = true ↔ i ≠ j := by
    rw [show (i != j) = !(i == j) from rfl, Bool.not_eq_true']
    simp [beq_eq_false_iff_ne]
  rw [h1, ne_eq, UScalar.val_eq_imp_iff]

theorem inbounds_step (j : Std.Usize) (hj : (j:Nat) ≤ 500) :
    (j:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hb]
  have := System.Platform.numBits_eq
  rcases this with h | h <;> rw [h] <;> norm_num <;> omega

theorem add_one_eq (j : Std.Usize) (hj : (j:Nat) ≤ 500) :
    (j + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok (UScalar.ofNatCore ((j:Nat) + 1) (inbounds_step j hj)) := by
  show SharedUScalar.Insts.CoreOpsArithAddUScalarUScalar.add j (1#usize : Std.Usize) = _
  unfold SharedUScalar.Insts.CoreOpsArithAddUScalarUScalar.add
  show UScalar.add j (1#usize : Std.Usize) = _
  unfold UScalar.add
  show ofOption (UScalar.tryMkOpt UScalarTy.Usize ((j:Nat) + (1:Nat))) Error.integerOverflow = _
  unfold UScalar.tryMkOpt
  rw [dif_pos (by simp only [UScalar.check_bounds]; exact decide_eq_true (inbounds_step j hj))]
  rfl

theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (body x >>= fun r =>
        match r with
          | ControlFlow.cont x => Aeneas.Std.loop body x
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

def ival (arr : Slice Std.I64) (k : Nat) : ℤ :=
  match arr.val[k]? with | some x => x.val | none => (0 : ℤ)

theorem ival_eq (arr : Slice Std.I64) (k : Nat) (hk : k < arr.val.length) :
    ival arr k = (arr.val[k]'hk).val := by
  unfold ival
  rw [getElem?_pos arr.val k hk]

theorem index_usize_eq (arr : Slice Std.I64) (k : Std.Usize) (hk : (k:Nat) < arr.val.length) :
    Slice.index_usize arr k = ok (arr.val[(k:Nat)]'hk) := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem hk]

def InnerP (arr : Slice Std.I64) (i : Std.Usize) (hin : (i:Nat) < arr.val.length)
    (n : Std.Usize) (j : Std.Usize) (found : Bool) : Prop :=
  found = true ∨ ∃ (k : Nat) (hk : k < (n:Nat)), (j:Nat) ≤ k ∧ (i:Nat) ≠ k ∧
    ival arr (i:Nat) = 2 * ival arr k

theorem inner_body (arr : Slice Std.I64) (n : Std.Usize) (found : Bool) (i j : Std.Usize) :
    check_if_exist_loop0_loop0.body arr n i found j =
      (if j < n then
        (if found then ok (done found) else
          ((if i != j then
              (do
                let i1 ← Slice.index_usize arr i
                let i2 ← Slice.index_usize arr j
                let i3 ← 2#i64 * i2
                if i1 = i3 then ok true else ok found)
            else ok found) >>= fun found1 =>
            ((j + 1#usize) >>= fun j1 => ok (cont (found1, j1)))))
        else ok (done found)) := by
  rfl

theorem mult_eq_ok (a : Std.I64) (hb : -1000 ≤ a.val ∧ a.val ≤ 1000) :
    (2#i64 * a : Result (IScalar IScalarTy.I64))
      = ok (IScalar.ofIntCore (2 * a.val) (by exact mult_bounds a hb)) := by
  show ofOption (Aeneas.Std.IScalar.tryMkOpt IScalarTy.I64 (↑(2#i64) * ↑a)) Error.integerOverflow = _
  unfold Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (by
    have he : (↑(2#i64) : ℤ) = 2 := rfl
    simp only [Aeneas.Std.IScalar.check_bounds, he]
    exact decide_eq_true (mult_bounds a hb))]
  show ok (IScalar.ofIntCore (↑(2#i64) * ↑a) _) = _
  rfl

theorem inner_eq (arr : Slice Std.I64) (n : Std.Usize) (i : Std.Usize)
    (hin : (i:Nat) < arr.val.length) (hn : (n:Nat) ≤ 500)
    (hnlen : (n:Nat) = arr.val.length)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∀ (m : Nat) (found : Bool) (j : Std.Usize),
      (n:Nat) - (j:Nat) ≤ m →
      ∃ b : Bool, check_if_exist_loop0_loop0 arr n found i j = ok b ∧
        (b = true ↔ InnerP arr i hin n j found) := by
  intro m
  induction m with
  | zero =>
    intro found j hm
    have hnj : ¬ (j < n) := by
      simp only [not_lt]
      have : (n:Nat) ≤ (j:Nat) := by omega
      exact this
    refine ⟨found, ?_, ?_⟩
    · show check_if_exist_loop0_loop0 arr n found i j = ok found
      rw [show check_if_exist_loop0_loop0 arr n found i j
            = Aeneas.Std.loop (fun x => match x with
                | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (found, j) from rfl,
          loop_eq]
      dsimp only
      rw [inner_body, if_neg hnj]
      simp
    · constructor
      · intro hf; exact Or.inl hf
      · rintro (hf | ⟨k, hk, hjk, _, _⟩)
        · exact hf
        · omega
  | succ m ih =>
    intro found j hm
    by_cases hjn : j < n
    · by_cases hfound : found = true
      · subst hfound
        refine ⟨true, ?_, ?_⟩
        · show check_if_exist_loop0_loop0 arr n true i j = ok true
          rw [show check_if_exist_loop0_loop0 arr n true i j
                = Aeneas.Std.loop (fun x => match x with
                    | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (true, j) from rfl,
                  loop_eq]
          dsimp only
          rw [inner_body]
          simp [hjn]
        · constructor
          · intro _; exact Or.inl rfl
          · intro _; rfl
      · have hfound' : found = false := by simpa using hfound
        subst hfound'
        have hjnN : (j:Nat) < (n:Nat) := by exact_mod_cast hjn
        have hjlen : (j:Nat) < arr.val.length := by rw [← hnlen]; exact hjnN
        have hilen : (i:Nat) < arr.val.length := hin
        set JNEXT : Std.Usize := UScalar.ofNatCore ((j:Nat) + 1)
            (inbounds_step j (by omega)) with hJNEXT
        have hJNEXTval : (JNEXT:Nat) = (j:Nat) + 1 := rfl
        set found1 : Bool := decide ((i:Nat) ≠ (j:Nat) ∧ ival arr (i:Nat) = 2 * ival arr (j:Nat)) with hfound1def
        have hIFB : (if (i != j) = true then
              do
                let i1 ← Slice.index_usize arr i
                let i2 ← Slice.index_usize arr j
                let i3 ← 2#i64 * i2
                if i1 = i3 then ok true else ok false
              else ok false)
              = (ok found1 : Result Bool) := by
          rw [index_usize_eq arr i hilen, index_usize_eq arr j hjlen]
          by_cases hij : (i != j) = true
          · have hineq : (i:Nat) ≠ (j:Nat) := by
              rw [usize_ne_eq] at hij; exact hij
            rw [if_pos hij]
            simp only [bind_ok]
            rw [mult_eq_ok (arr.val[(j:Nat)]'hjlen) (hbounds (j:Nat) hjlen)]
            simp only [bind_ok]
            congr 1
            set ob : Std.I64 :=
              IScalar.ofIntCore (2 * (arr.val[(j:Nat)]'hjlen).val)
                (mult_bounds (arr.val[(j:Nat)]'hjlen) (hbounds (j:Nat) hjlen)) with hob
            have hval : ob.val = 2 * (arr.val[(j:Nat)]'hjlen).val :=
              ofIntCore_val _ (mult_bounds (arr.val[(j:Nat)]'hjlen) (hbounds (j:Nat) hjlen))
            have hcond : ((arr.val[(i:Nat)]'hilen) = ob) ↔
                ((arr.val[(i:Nat)]'hilen).val = 2 * (arr.val[(j:Nat)]'hjlen).val) := by
              rw [IScalar.val_eq_imp_iff, hval]
            by_cases hc : (arr.val[(i:Nat)]'hilen).val = 2 * (arr.val[(j:Nat)]'hjlen).val
            · have htrue : decide ((i:Nat) ≠ (j:Nat) ∧ ival arr (i:Nat) = 2 * ival arr (j:Nat)) = true := by
                rw [decide_eq_true_eq]
                refine ⟨hineq, ?_⟩
                rw [ival_eq arr i hilen, ival_eq arr j hjlen]; exact hc
              rw [hfound1def, if_pos (hcond.mpr hc)]; congr 1; exact htrue.symm
            · have hfalse : decide ((i:Nat) ≠ (j:Nat) ∧ ival arr (i:Nat) = 2 * ival arr (j:Nat)) = false := by
                rw [decide_eq_false_iff_not]
                rintro ⟨_, hv⟩
                rw [ival_eq arr i hilen, ival_eq arr j hjlen] at hv
                exact hc hv
              rw [hfound1def, if_neg (fun h => hc (hcond.mp h))]; congr 1; exact hfalse.symm
          · have heqj : (i:Nat) = (j:Nat) := by
              rw [usize_ne_eq] at hij; push_neg at hij; exact hij
            rw [if_neg hij]
            rw [hfound1def]
            have : decide ((i:Nat) ≠ (j:Nat) ∧ ival arr (i:Nat) = 2 * ival arr (j:Nat)) = false := by
              simp only [decide_eq_false_iff_not, not_and]
              intro h; exact absurd heqj h
            simp [this]
        have hstep : check_if_exist_loop0_loop0 arr n false i j
            = check_if_exist_loop0_loop0 arr n found1 i JNEXT := by
          rw [show check_if_exist_loop0_loop0 arr n false i j
                = Aeneas.Std.loop (fun x => match x with
                    | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (false, j) from rfl,
                loop_eq]
          dsimp only
          rw [inner_body, if_pos hjn, if_neg (by simp)]
          rw [hIFB, add_one_eq j (by omega)]
          rw [show check_if_exist_loop0_loop0 arr n found1 i JNEXT
                = Aeneas.Std.loop (fun x => match x with
                    | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (found1, JNEXT) from rfl,
                loop_eq]
          simp
          rw [← loop_eq (fun x => match x with
              | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (found1, JNEXT)]
        rw [hstep]
        have hdist : (n:Nat) - (JNEXT:Nat) ≤ m := by
          rw [hJNEXTval]; omega
        obtain ⟨b, hb_eq, hb_iff⟩ := ih found1 JNEXT hdist
        refine ⟨b, hb_eq, ?_⟩
        rw [hb_iff]
        constructor
        · rintro (hf | ⟨k, hk, hjk, hik, hval⟩)
          · have hdec : decide ((i:Nat) ≠ (j:Nat) ∧ ival arr (i:Nat) = 2 * ival arr (j:Nat)) = true := by
              rw [← hfound1def]; exact hf
            rw [decide_eq_true_eq] at hdec
            refine Or.inr ⟨(j:Nat), by omega, le_refl _, hdec.1, hdec.2⟩
          · rcases Nat.lt_or_ge (j:Nat) k with hlt | hge
            · exact Or.inr ⟨k, hk, by omega, hik, hval⟩
            · have hkeq : k = (j:Nat) := by omega
              subst hkeq
              exact Or.inr ⟨(j:Nat), hk, le_refl _, hik, hval⟩
        · intro hP
          rcases hP with hf | ⟨k, hk, hjk, hik, hval⟩
          · exact absurd hf (by simp)
          · rcases Nat.lt_or_ge (j:Nat) k with hlt | hge
            · refine Or.inr ⟨k, hk, by rw [hJNEXTval]; omega, hik, hval⟩
            · have hkeq : k = (j:Nat) := by omega
              subst hkeq
              refine Or.inl ?_
              have hv : ival arr (i:Nat) = 2 * ival arr (j:Nat) := hval
              have hineq : (i:Nat) ≠ (j:Nat) := hik
              rw [hfound1def]
              simp only [decide_eq_true_eq]
              exact ⟨hineq, hv⟩
    · have hnj : ¬ (j < n) := hjn
      have hlenj : (n:Nat) ≤ (j:Nat) := by simp only [not_lt] at hnj; exact hnj
      refine ⟨found, ?_, ?_⟩
      · show check_if_exist_loop0_loop0 arr n found i j = ok found
        rw [show check_if_exist_loop0_loop0 arr n found i j
              = Aeneas.Std.loop (fun x => match x with
                  | (found1, j1) => check_if_exist_loop0_loop0.body arr n i found1 j1) (found, j) from rfl,
                loop_eq]
        dsimp only
        rw [inner_body, if_neg hnj]
        simp
      · constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | ⟨k, hk, hjk, _, _⟩)
          · exact hf
          · omega

theorem outer_body (arr : Slice Std.I64) (n : Std.Usize) (found : Bool) (i : Std.Usize) :
    check_if_exist_loop0.body arr n found i =
      (if i < n then
        (if found then ok (done found) else
          ((check_if_exist_loop0_loop0 arr n found i 0#usize) >>= fun found1 =>
            ((i + 1#usize) >>= fun i1 => ok (cont (found1, i1)))))
        else ok (done found)) := by
  rfl

theorem zero_usize_val : ((0#usize : Std.Usize) : Nat) = 0 := rfl

theorem outer_eq (arr : Slice Std.I64) (n : Std.Usize)
    (hn : (n:Nat) ≤ 500)
    (hnlen : (n:Nat) = arr.val.length)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∀ (m : Nat) (i : Std.Usize) (hin : (i:Nat) < arr.val.length),
      ∀ (found : Bool),
      (n:Nat) - (i:Nat) ≤ m →
      ∃ b : Bool, check_if_exist_loop0 arr n found i = ok b ∧
        (b = true ↔ (found = true ∨ ∃ (i' : Nat) (hi' : i' < (n:Nat)) (k : Nat)
            (hk : k < (n:Nat)), (i:Nat) ≤ i' ∧ i' ≠ k ∧
            ival arr i' = 2 * ival arr k)) := by
  intro m
  induction m with
  | zero =>
    intro i hin found hm
    have hin2 : ¬ (i < n) := by
      simp only [not_lt]
      have : (n:Nat) ≤ (i:Nat) := by omega
      exact this
    refine ⟨found, ?_, ?_⟩
    · show check_if_exist_loop0 arr n found i = ok found
      rw [show check_if_exist_loop0 arr n found i
            = Aeneas.Std.loop (fun x => match x with
                | (found1, i1) => check_if_exist_loop0.body arr n found1 i1) (found, i) from rfl,
          loop_eq]
      dsimp only
      rw [outer_body, if_neg hin2]
      simp
    · constructor
      · intro hf; exact Or.inl hf
      · rintro (hf | ⟨i', hi', k, hk, hge, _, _⟩)
        · exact hf
        · omega
  | succ m ih =>
    intro i hin found hm
    by_cases hin' : (i:Nat) < (n:Nat)
    · have hinB : i < n := by exact_mod_cast hin'
      by_cases hfound : found = true
      · subst hfound
        refine ⟨true, ?_, ?_⟩
        · show check_if_exist_loop0 arr n true i = ok true
          rw [show check_if_exist_loop0 arr n true i
                = Aeneas.Std.loop (fun x => match x with
                    | (found1, i1) => check_if_exist_loop0.body arr n found1 i1) (true, i) from rfl,
                  loop_eq]
          dsimp only
          rw [outer_body]
          simp [hinB]
        · constructor
          · intro _; exact Or.inl rfl
          · intro _; rfl
      · have hfound' : found = false := by simpa using hfound
        subst hfound'
        have hinlen : (i:Nat) < arr.val.length := by rw [← hnlen]; exact hin'
        have hinner := inner_eq arr n i hinlen hn hnlen hbounds n false (0#usize)
          (by simp)
        obtain ⟨b, hb_eq, hb_iff⟩ := hinner
        set INEXT : Std.Usize := UScalar.ofNatCore ((i:Nat) + 1)
            (inbounds_step i (by omega)) with hINEXT
        have hINEXTval : (INEXT:Nat) = (i:Nat) + 1 := rfl
        have hstep : check_if_exist_loop0 arr n false i
            = check_if_exist_loop0 arr n b INEXT := by
          conv_lhs =>
            rw [show check_if_exist_loop0 arr n false i
                  = Aeneas.Std.loop (fun x => match x with
                      | (found1, i1) => check_if_exist_loop0.body arr n found1 i1) (false, i) from rfl,
                loop_eq]
          dsimp only
          rw [outer_body, if_pos hinB, if_neg (by simp)]
          rw [hb_eq]
          rw [add_one_eq i (by omega)]
          simp
          rfl
        rw [hstep]
        by_cases hinNEXTlt : (i:Nat) + 1 < (n:Nat)
        · have hinNEXT : (INEXT:Nat) < arr.val.length := by
            rw [hINEXTval]; rw [← hnlen]; omega
          have hdist : (n:Nat) - (INEXT:Nat) ≤ m := by
            rw [hINEXTval]; omega
          obtain ⟨b2, hb2_eq, hb2_iff⟩ := ih INEXT hinNEXT b hdist
          refine ⟨b2, hb2_eq, ?_⟩
          rw [hb2_iff]
          constructor
          · rintro (hb | ⟨i', hi', k, hk, hge, hineq, hval⟩)
            · rw [hb_iff] at hb
              rcases hb with hf | ⟨k, hk0, hge0, hineq, hval⟩
              · exact absurd hf (by simp)
              · exact Or.inr ⟨i, by omega, k, hk0, le_refl _, hineq, hval⟩
            · exact Or.inr ⟨i', hi', k, hk, by omega, hineq, hval⟩
          · rintro (hf | ⟨i', hi', k, hk, hge, hineq, hval⟩)
            · exact absurd hf (by simp)
            · rcases Nat.lt_or_ge (i:Nat) i' with hlt | hge2
              · exact Or.inr ⟨i', hi', k, hk, by rw [hINEXTval]; omega, hineq, hval⟩
              · have hieq : i' = (i:Nat) := by omega
                subst hieq
                refine Or.inl ?_
                rw [hb_iff]
                exact Or.inr ⟨k, hk, Nat.zero_le _, hineq, hval⟩
        · have hniNEXT : ¬ (INEXT < n) := by
            simp only [not_lt]
            exact_mod_cast (by rw [hINEXTval]; omega : (n:Nat) ≤ (INEXT:Nat))
          refine ⟨b, ?_, ?_⟩
          · show check_if_exist_loop0 arr n b INEXT = ok b
            rw [show check_if_exist_loop0 arr n b INEXT
                  = Aeneas.Std.loop (fun x => match x with
                      | (found1, i1) => check_if_exist_loop0.body arr n found1 i1) (b, INEXT) from rfl,
                loop_eq]
            dsimp only
            rw [outer_body, if_neg hniNEXT]
            simp
          · rw [hb_iff]
            constructor
            · rintro (hf | ⟨k, hk0, hge0, hineq, hval⟩)
              · exact absurd hf (by simp)
              · exact Or.inr ⟨i, by omega, k, hk0, le_refl _, hineq, hval⟩
            · rintro (hf | ⟨i', hi', k, hk, hge, hineq, hval⟩)
              · exact absurd hf (by simp)
              · have hieq : i' = (i:Nat) := by omega
                subst hieq
                exact Or.inr ⟨k, hk, Nat.zero_le _, hineq, hval⟩
    · have hni : ¬ (i < n) := by exact_mod_cast hin'
      have hlenj : (n:Nat) ≤ (i:Nat) := by simp only [not_lt] at hni; exact hni
      refine ⟨found, ?_, ?_⟩
      · show check_if_exist_loop0 arr n found i = ok found
        rw [show check_if_exist_loop0 arr n found i
              = Aeneas.Std.loop (fun x => match x with
                  | (found1, i1) => check_if_exist_loop0.body arr n found1 i1) (found, i) from rfl,
                loop_eq]
        dsimp only
        rw [outer_body, if_neg hni]
        simp
      · constructor
        · intro hf; exact Or.inl hf
        · rintro (hf | ⟨k, hk, hik, _⟩)
          · exact hf
          · omega

end -- Aegis.CheckIfExist.SpecHelpers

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
  sorry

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
  sorry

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
  intro hres
  -- set up the length as a Usize and apply `outer_eq` at i = 0
  set n : Std.Usize := Slice.len arr with hn_def
  have hnlen : (n:Nat) = arr.val.length := rfl
  have hn : (n:Nat) ≤ 500 := by rw [hnlen]; exact hlen_hi
  have hinlen : ((0#usize : Std.Usize):Nat) < arr.val.length := by
    rw [zero_usize_val]; omega
  have hcheck : check_if_exist arr = check_if_exist_loop0 arr n false 0#usize := rfl
  obtain ⟨b, hb_eq, hb_iff⟩ :=
    outer_eq arr n hn hnlen hbounds n 0#usize hinlen false (by simp)
  -- from `hres`, the result is `ok true`, so `b = true`
  rw [hcheck, hb_eq] at hres
  have hbtrue : b = true := by
    simpa using hres
  rw [hb_iff] at hbtrue
  rcases hbtrue with hf | ⟨i', hi', k, hk, _hge, hineq, hval⟩
  · exact absurd hf (by simp)
  · -- i' and k are the Nat indices
    have hi'len : i' < arr.val.length := by rw [← hnlen]; exact hi'
    have hklen : k < arr.val.length := by rw [← hnlen]; exact hk
    refine ⟨i', hi'len, k, hklen, hineq, ?_, ?_, ?_⟩
    · -- 2 ∣ arr[i'].val
      have hv : (arr.val[i']'hi'len).val = 2 * (arr.val[k]'hklen).val := by
        rw [← ival_eq arr i' hi'len, ← ival_eq arr k hklen]; exact hval
      rw [hv]; exact Dvd.intro _ rfl
    · -- arr[k].val = arr[i'].val / 2
      have hv : (arr.val[i']'hi'len).val = 2 * (arr.val[k]'hklen).val := by
        rw [← ival_eq arr i' hi'len, ← ival_eq arr k hklen]; exact hval
      rw [hv, Int.mul_ediv_cancel_left _ (by norm_num)]
    · -- arr[i'].val = 2 * arr[k].val
      rw [← ival_eq arr i' hi'len, ← ival_eq arr k hklen]; exact hval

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
  sorry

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
