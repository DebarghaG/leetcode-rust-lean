import Aegis.IsOneBitCharacter.Code.Funs
import Aeneas

/-
Proof of `spec_4` (1-bit-and-2-bit-characters).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsOneBitCharacter.CorrectionHelpers

/-!
# Correctness helpers for `spec_4`

We define a pure recursive function `walkBitsAux` that captures the position reached
by the loop in `is_one_bit_character`, prove the loop equals it, and then prove
that under the `spec_4` hypotheses the walk ends at position `n` (so the result
bool is `false`).
-/


open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsOneBitCharacter

namespace Aegis.IsOneBitCharacter.Correction

/-- Fuel-bounded version of the walk, structurally recursive on the fuel `k`.
`walkBitsAux k bits n i` computes the final position reached from `i`, provided
`k ≥ n - i`. -/
def walkBitsAux (k : ℕ) (bits : List Std.I64) (n : ℕ) (i : ℕ) : ℕ :=
  match k with
  | 0 => i
  | k + 1 =>
      if n ≤ i + 1 then i
      else if bits.getD i (0#i64) = (0#i64) then
        walkBitsAux k bits n (i + 1)
      else walkBitsAux k bits n (i + 2)

def walkBits (bits : List Std.I64) (n : ℕ) (i : ℕ) : ℕ :=
  walkBitsAux n bits n i

/-- Generic one-step unfolding of a `loop` computation. -/
theorem loop_gen (α β : Type) (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a = Std.bind (f a) (fun r => match r with
        | cont x => loop f x
        | done x => ok x) := by
  conv_lhs => rw [loop]
  rfl

/-- Value of adding a natural constant to a `Usize`. -/
theorem usize_add_val (p : Std.Usize) (c : ℕ) (hc : c ≤ UScalar.cMax UScalarTy.Usize)
    (h : (p:ℕ) + c < 2 ^ UScalarTy.Usize.numBits) :
    (p + (c#usize : Std.Usize) : Result (UScalar UScalarTy.Usize)) =
      Result.ok (UScalar.ofNatCore ((p:ℕ) + c) h) := by
  show UScalar.add p (UScalar.ofNatCore c (UScalar.bound_suffices UScalarTy.Usize c hc)) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  simp only [decide_eq_true_eq]
  rw [dif_pos]
  · show Result.ofOption (some _) _ = _
    rfl
  · simp only [UScalar.ofNatCore_val_eq]
    exact h

/-- Comparison of two `ofNatCore`-built `Usize`s reduces to a `ℕ` comparison. -/
theorem usize_ofNatCore_lt (a b : ℕ) (ha : a < 2 ^ UScalarTy.Usize.numBits)
    (hb : b < 2 ^ UScalarTy.Usize.numBits) :
    (UScalar.ofNatCore a ha : Std.Usize) < UScalar.ofNatCore b hb ↔ a < b := by
  rw [Bvify.Usize.lt_bv]
  show (⟨a, ha⟩ : Fin _).val < (⟨b, hb⟩ : Fin _).val ↔ a < b
  rfl

/-- `index_usize` at an in-range `ofNatCore` index reads the list element. -/
theorem index_usize_ofNatCore (v : Slice Std.I64) (m : ℕ) (hmb : m < 2 ^ UScalarTy.Usize.numBits)
    (hm : m < v.val.length) :
    Slice.index_usize v (UScalar.ofNatCore m (by simpa using hmb)) =
      Result.ok (v.val[m]!) := by
  unfold Slice.index_usize
  conv_lhs => rw [show v[(UScalar.ofNatCore m (by simpa using hmb) : Std.Usize)]?
        = v.val[m]? from rfl]
  rw [List.getElem?_eq_getElem hm]
  show Result.ok (v.val[m]) = Result.ok (v.val[m]!)
  congr 1
  exact List.Inhabited_getElem_eq_getElem! v.val m hm

/-- One iteration of the loop, expressed in terms of `walkBitsAux`.  The loop body
started at position `p` with fuel `k + 1`, where `n ≤ ↑p + (k+1)`. -/
theorem loop_body_step_zero (bits : Slice Std.I64) (n : ℕ) (hn : n < 2 ^ UScalarTy.Usize.numBits)
    (p : Std.Usize) (hp : (p:ℕ) < 2 ^ UScalarTy.Usize.numBits)
    (hp1 : (p:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hp2 : (p:ℕ) + 2 < 2 ^ UScalarTy.Usize.numBits)
    (hnlen : n ≤ bits.val.length)
    (hplen : (p:ℕ) ≤ bits.val.length) :
    ((n ≤ (p:ℕ) + 1 →
        is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p = Result.ok (done p)) ∧
      (¬ (n ≤ (p:ℕ) + 1) →
        bits.val[(p:ℕ)]! = (0#i64) →
          is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
            Result.ok (cont (UScalar.ofNatCore ((p:ℕ)+1) hp1))) ∧
      (¬ (n ≤ (p:ℕ) + 1) →
        bits.val[(p:ℕ)]! ≠ (0#i64) →
          is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
            Result.ok (cont (UScalar.ofNatCore ((p:ℕ)+2) hp2)))) := by
  constructor
  · intro hle
    unfold is_one_bit_character_loop.body
    rw [show (p + 1#usize : Result (UScalar UScalarTy.Usize)) =
        Result.ok (UScalar.ofNatCore ((p:ℕ)+1) hp1) from
      usize_add_val p 1 (by decide) hp1]
    rw [bind_ok]
    have hcond : ¬ ((UScalar.ofNatCore ((p:ℕ)+1) hp1 : Std.Usize) < UScalar.ofNatCore n hn) := by
      rw [usize_ofNatCore_lt]; omega
    rw [if_neg hcond]
  · constructor
    · intro hlt hbit
      have hlt' : (p:ℕ) < bits.val.length := by omega
      unfold is_one_bit_character_loop.body
      rw [show (p + 1#usize : Result (UScalar UScalarTy.Usize)) =
          Result.ok (UScalar.ofNatCore ((p:ℕ)+1) hp1) from
        usize_add_val p 1 (by decide) hp1]
      rw [bind_ok]
      rw [if_pos (by rw [usize_ofNatCore_lt]; omega :
        (UScalar.ofNatCore ((p:ℕ)+1) hp1 : Std.Usize) < UScalar.ofNatCore n hn)]
      have hidx : bits.index_usize p = Result.ok ((0#i64 : Std.I64)) := by
        unfold Slice.index_usize
        conv_lhs => rw [show bits[p]? = bits.val[(p:ℕ)]? from rfl]
        rw [show bits.val[(p:ℕ)]? = some bits.val[(p:ℕ)] from List.getElem?_eq_getElem hlt']
        show Result.ok (bits.val[(p:ℕ)]) = Result.ok (0#i64)
        congr 1
        exact (List.Inhabited_getElem_eq_getElem! bits.val (p:ℕ) hlt').trans hbit
      rw [hidx, bind_ok]
      simp
    · intro hlt hbit
      have hlt' : (p:ℕ) < bits.val.length := by omega
      unfold is_one_bit_character_loop.body
      rw [show (p + 1#usize : Result (UScalar UScalarTy.Usize)) =
          Result.ok (UScalar.ofNatCore ((p:ℕ)+1) hp1) from
        usize_add_val p 1 (by decide) hp1]
      rw [bind_ok]
      rw [if_pos (by rw [usize_ofNatCore_lt]; omega :
        (UScalar.ofNatCore ((p:ℕ)+1) hp1 : Std.Usize) < UScalar.ofNatCore n hn)]
      have hidx : bits.index_usize p = Result.ok (bits.val[(p:ℕ)]!) := by
        unfold Slice.index_usize
        conv_lhs => rw [show bits[p]? = bits.val[(p:ℕ)]? from rfl]
        rw [show bits.val[(p:ℕ)]? = some bits.val[(p:ℕ)] from List.getElem?_eq_getElem hlt']
        show Result.ok (bits.val[(p:ℕ)]) = Result.ok (bits.val[(p:ℕ)]!)
        congr 1
        exact List.Inhabited_getElem_eq_getElem! bits.val (p:ℕ) hlt'
      rw [hidx, bind_ok]
      rw [if_neg (by simpa using hbit)]
      rw [show (p + 2#usize : Result (UScalar UScalarTy.Usize)) =
          Result.ok (UScalar.ofNatCore ((p:ℕ)+2) hp2) from
        usize_add_val p 2 (by decide) hp2]
      rw [bind_ok]

/-- `walkBitsAux` never overshoots `n` when started from a position `≤ n`. -/
theorem walkBitsAux_le (bits : List Std.I64) (n : ℕ) :
    ∀ (k i : ℕ), i ≤ n → walkBitsAux k bits n i ≤ n := by
  intro k
  induction k with
  | zero => intro i hi; simpa [walkBitsAux] using hi
  | succ k ih =>
      intro i hi
      unfold walkBitsAux
      by_cases hle : n ≤ i + 1
      · rw [if_pos hle]; exact hi
      · rw [if_neg hle]
        by_cases hbit : bits.getD i (0#i64) = (0#i64)
        · rw [if_pos hbit]; apply ih; omega
        · rw [if_neg hbit]; apply ih; omega

/-- Termination case of the loop body (no bit read, so no range hypothesis needed). -/
theorem loop_body_term (bits : Slice Std.I64) (n : ℕ) (hn : n < 2 ^ UScalarTy.Usize.numBits)
    (p : Std.Usize) (hp1 : (p:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hle : n ≤ (p:ℕ) + 1) :
    is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p = Result.ok (done p) := by
  unfold is_one_bit_character_loop.body
  rw [show (p + 1#usize : Result (UScalar UScalarTy.Usize)) =
      Result.ok (UScalar.ofNatCore ((p:ℕ)+1) hp1) from
    usize_add_val p 1 (by decide) hp1]
  rw [bind_ok]
  have hcond : ¬ ((UScalar.ofNatCore ((p:ℕ)+1) hp1 : Std.Usize) < UScalar.ofNatCore n hn) := by
    rw [usize_ofNatCore_lt]; omega
  rw [if_neg hcond]

/-- Bridge: the loop starting at position `p` with fuel `k` computes exactly
`UScalar.ofNatCore (walkBitsAux k bits n ↑p) _`, provided `n ≤ ↑p + k`,
`↑p ≤ n` and `↑p < bits.val.length`. -/
theorem loop_eq_walk (bits : Slice Std.I64) (n : ℕ) (hn : n < 2 ^ UScalarTy.Usize.numBits)
    (hbnd : n + 2 < 2 ^ UScalarTy.Usize.numBits) (hlen : n ≤ bits.val.length) :
    ∀ (k : ℕ) (p : Std.Usize), (p:ℕ) ≤ n → n ≤ (p:ℕ) + k → (p:ℕ) ≤ bits.val.length →
        ∃ v : Std.Usize, (v:ℕ) = walkBitsAux k bits.val n (p:ℕ) ∧
          is_one_bit_character_loop bits (UScalar.ofNatCore n hn) p = Result.ok v := by
  intro k
  induction k with
  | zero =>
      intro p hpn hk hlenp
      have hp : (p:ℕ) < 2 ^ UScalarTy.Usize.numBits := by omega
      have hp1 : (p:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      unfold is_one_bit_character_loop
      rw [loop_gen]
      have hbody : is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
          Result.ok (done p) :=
        loop_body_term bits n hn p hp1 (by omega : n ≤ (p:ℕ) + 1)
      rw [hbody, bind_ok]
      exact ⟨p, by simp [walkBitsAux], rfl⟩
  | succ k ih =>
      intro p hpn hk hlenp
      have hp : (p:ℕ) < 2 ^ UScalarTy.Usize.numBits := by omega
      have hp1 : (p:ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      have hp2 : (p:ℕ) + 2 < 2 ^ UScalarTy.Usize.numBits := by omega
      unfold is_one_bit_character_loop
      rw [loop_gen]
      by_cases hle : n ≤ (p:ℕ) + 1
      · have hbody : is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
            Result.ok (done p) := loop_body_term bits n hn p hp1 hle
        rw [hbody, bind_ok]
        refine ⟨p, ?_, rfl⟩
        unfold walkBitsAux
        rw [if_pos hle]
      · have hlt' : (p:ℕ) < bits.val.length := by omega
        rcases eq_or_ne (bits.val[(p:ℕ)]!) (0#i64) with hbit0 | hbit1
        · have hbody : is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
              Result.ok (cont (UScalar.ofNatCore ((p:ℕ)+1) hp1)) :=
            (loop_body_step_zero bits n hn p hp hp1 hp2 hlen hlenp).2.1 hle hbit0
          rw [hbody, bind_ok]
          have hIH := ih (UScalar.ofNatCore ((p:ℕ)+1) hp1)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
          obtain ⟨v, hv, heq⟩ := hIH
          refine ⟨v, ?_, heq⟩
          rw [hv]
          simp only [UScalar.ofNatCore_val_eq]
          conv_rhs => unfold walkBitsAux
          rw [if_neg hle]
          have hgetd : bits.val.getD (p:ℕ) (0#i64) = bits.val[(p:ℕ)]! := by
            rw [List.getD_eq_getElem _ _ hlt']
            exact List.Inhabited_getElem_eq_getElem! bits.val (p:ℕ) hlt'
          rw [hgetd, if_pos hbit0]
        · have hbody : is_one_bit_character_loop.body bits (UScalar.ofNatCore n hn) p =
              Result.ok (cont (UScalar.ofNatCore ((p:ℕ)+2) hp2)) :=
            (loop_body_step_zero bits n hn p hp hp1 hp2 hlen hlenp).2.2 hle hbit1
          rw [hbody, bind_ok]
          have hIH := ih (UScalar.ofNatCore ((p:ℕ)+2) hp2)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
            (by simp only [UScalar.ofNatCore_val_eq]; omega)
          obtain ⟨v, hv, heq⟩ := hIH
          refine ⟨v, ?_, heq⟩
          rw [hv]
          simp only [UScalar.ofNatCore_val_eq]
          conv_rhs => unfold walkBitsAux
          rw [if_neg hle]
          have hgetd : bits.val.getD (p:ℕ) (0#i64) = bits.val[(p:ℕ)]! := by
            rw [List.getD_eq_getElem _ _ hlt']
            exact List.Inhabited_getElem_eq_getElem! bits.val (p:ℕ) hlt'
          rw [hgetd, if_neg hbit1]

/-- `walkBitsAux` started at position `n` immediately terminates at `n`. -/
theorem walkBitsAux_self (bits : List Std.I64) (n : ℕ) (k : ℕ) :
    walkBitsAux k bits n n = n := by
  rcases k with _ | k
  · rfl
  · unfold walkBitsAux
    rw [if_pos (by omega : n ≤ n + 1)]

/-- Under the `spec_4` bit conditions, starting from any position `i ≤ n - 2`,
the walk reaches position `n`. -/
theorem walkBitsAux_reach (bits : List Std.I64) (n : ℕ) (hn : 2 ≤ n) (hlen : n ≤ bits.length)
    (hpenult : bits[(n - 2)]! = (1#i64)) (hlast : bits[(n - 1)]! = (0#i64))
    (hprev : n = 2 ∨ bits[(n - 3)]! = (0#i64)) :
    ∀ (k i : ℕ), i ≤ n - 2 → n - i ≤ k → walkBitsAux k bits n i = n := by
  intro k
  induction k with
  | zero => intro i hi hk; omega
  | succ k ih =>
      intro i hi hk
      by_cases hcase : i = n - 2
      · subst hcase
        unfold walkBitsAux
        have hbit : bits.getD (n - 2) (0#i64) ≠ (0#i64) := by
          rw [List.getD_eq_getElem _ _ (by omega : (n - 2) < bits.length)]
          rw [List.Inhabited_getElem_eq_getElem! bits (n - 2) (by omega : (n - 2) < bits.length)]
          rw [hpenult]; decide
        rw [if_neg (by omega : ¬ n ≤ (n - 2) + 1), if_neg hbit]
        have : n - 2 + 2 = n := by omega
        rw [this, walkBitsAux_self]
      · have hlt : i < n - 2 := by omega
        by_cases hcase3 : i = n - 3
        · subst hcase3
          have hn3 : 3 ≤ n := by omega
          have hprev0 : bits[(n - 3)]! = (0#i64) := by
            rcases hprev with h | h
            · omega
            · exact h
          have hbit0 : bits.getD (n - 3) (0#i64) = (0#i64) := by
            rw [List.getD_eq_getElem _ _ (by omega : (n - 3) < bits.length)]
            rw [List.Inhabited_getElem_eq_getElem! bits (n - 3) (by omega : (n - 3) < bits.length)]
            exact hprev0
          unfold walkBitsAux
          rw [if_neg (by omega : ¬ n ≤ (n - 3) + 1), if_pos hbit0]
          have hpos_eq : n - 3 + 1 = n - 2 := by omega
          rw [hpos_eq]
          apply ih (n - 2) (le_refl _) (by omega)
        · have hlt2 : i < n - 3 := by omega
          by_cases hbit0 : bits.getD i (0#i64) = (0#i64)
          · unfold walkBitsAux
            rw [if_neg (by omega : ¬ n ≤ i + 1), if_pos hbit0]
            apply ih (i + 1) (by omega) (by omega)
          · unfold walkBitsAux
            rw [if_neg (by omega : ¬ n ≤ i + 1), if_neg hbit0]
            apply ih (i + 2) (by omega) (by omega)

/-- Conversion from `bitAt`-style hypothesis to `getElem!`. -/
theorem bitAt_zero_conv (l : List Std.I64) (i : ℕ) (hi : i < l.length)
    (h : (l[i]?).map (fun x => x.val) = some (0:ℤ)) : l[i]! = (0#i64) := by
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← List.Inhabited_getElem_eq_getElem! l i hi]
  exact IScalar.val_eq_imp _ _ (by exact_mod_cast h)

/-- Conversion from `bitAt`-style hypothesis to `getElem!`. -/
theorem bitAt_one_conv (l : List Std.I64) (i : ℕ) (hi : i < l.length)
    (h : (l[i]?).map (fun x => x.val) = some (1:ℤ)) : l[i]! = (1#i64) := by
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← List.Inhabited_getElem_eq_getElem! l i hi]
  exact IScalar.val_eq_imp _ _ (by exact_mod_cast h)

/-- Full correctness argument for `spec_4`. -/
theorem spec_4_aux (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → (bits.val[i]?).map (fun x => x.val) = some 0 ∨
        (bits.val[i]?).map (fun x => x.val) = some 1)
    (hlast : (bits.val[(n - 1)]?).map (fun x => x.val) = some 0)
    (hn : 2 ≤ n)
    (hpenult : (bits.val[(n - 2)]?).map (fun x => x.val) = some 1)
    (hprev : n = 2 ∨ (bits.val[(n - 3)]?).map (fun x => x.val) = some 0) :
    ∃ r, is_one_bit_character bits = ok r ∧ r = false := by
  have hnum : (32:ℕ) ≤ UScalarTy.Usize.numBits := by
    show (32:ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  have hlen_lt : bits.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have : bits.val.length ≤ 1000 := by omega
    calc bits.val.length ≤ 1000 := this
      _ < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnum
  have hn_lt : n < 2 ^ UScalarTy.Usize.numBits := by rw [← hlen]; exact hlen_lt
  have hbig : (1002:ℕ) < 2 ^ UScalarTy.Usize.numBits :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hnum)
  have hbnd : n + 2 < 2 ^ UScalarTy.Usize.numBits := by omega
  have hlen_ge : n ≤ bits.val.length := by rw [hlen]
  have hsl : Slice.len bits = UScalar.ofNatCore n hn_lt := by
    unfold Slice.len
    congr 1
  have hlast' : bits.val[(n - 1)]! = (0#i64) := by
    apply bitAt_zero_conv bits.val (n - 1) (by omega)
    exact hlast
  have hpenult' : bits.val[(n - 2)]! = (1#i64) := by
    apply bitAt_one_conv bits.val (n - 2) (by omega)
    exact hpenult
  have hprev' : n = 2 ∨ bits.val[(n - 3)]! = (0#i64) := by
    rcases hprev with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      apply bitAt_zero_conv bits.val (n - 3) (by omega)
      exact h
  have hloop : is_one_bit_character_loop bits (UScalar.ofNatCore n hn_lt) 0#usize =
      Result.ok (UScalar.ofNatCore n hn_lt) := by
    have := loop_eq_walk bits n hn_lt hbnd hlen_ge n (0#usize)
      (by simp only [UScalar.ofNatCore_val_eq]; omega)
      (by simp only [UScalar.ofNatCore_val_eq]; omega)
      (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨v, hv, heq⟩ := this
    have hreach : walkBitsAux n bits.val n (0#usize : Std.Usize).val = n := by
      have := walkBitsAux_reach bits.val n hn hlen_ge hpenult' hlast' hprev' n 0
        (by omega) (by omega)
      simpa using this
    rw [hreach] at hv
    have hveq : v = UScalar.ofNatCore n hn_lt := by
      apply UScalar.val_eq_imp_iff.mpr
      rw [hv]; simp only [UScalar.ofNatCore_val_eq]
    rw [hveq] at heq
    exact heq
  refine ⟨false, ?_, rfl⟩
  have hn1 : n + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
  have hstep : (UScalar.ofNatCore n hn_lt + 1#usize : Result (UScalar UScalarTy.Usize)) =
      Result.ok (UScalar.ofNatCore (n + 1) hn1) :=
    usize_add_val (UScalar.ofNatCore n hn_lt) 1 (by decide) (by
      simp only [UScalar.ofNatCore_val_eq]; omega)
  have hne : (UScalar.ofNatCore (n + 1) hn1 : Std.Usize) ≠ UScalar.ofNatCore n hn_lt := by
    intro heq
    have := UScalar.val_eq_imp_iff.mp heq
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  unfold is_one_bit_character
  rw [hsl]
  simp only [bind_ok, hloop, hstep]
  congr 1
  rw [decide_eq_false_iff_not]
  exact hne

end Aegis.IsOneBitCharacter.Correction

end -- Aegis.IsOneBitCharacter.CorrectionHelpers

/-!
# Specifications of `Aegis.IsOneBitCharacter.is_one_bit_character`

LeetCode problem `1-bit-and-2-bit-characters`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsOneBitCharacter

def bitAt (l : List Std.I64) (i : ℕ) : Option ℤ := (l[i]?).map (fun x => x.val)

def suffixOnesLen (l : List Std.I64) : ℕ :=
  (l.dropLast.reverse.takeWhile (fun x => x.val = 1)).length

def mkSlice (l : List Std.I64) (h : l.length ≤ Std.Usize.max) : Slice Std.I64 :=
  ⟨l.length, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem mkSlice_val (l : List Std.I64) (h : l.length ≤ Std.Usize.max) :
    (mkSlice l h).val = l := by
  simp [mkSlice, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

def dropSlice (bits : Slice Std.I64) (i : ℕ) : Slice Std.I64 :=
  mkSlice (bits.val.drop i) (by
    have hlen : bits.val.length = bits.leng := by
      simpa [Slice.val] using Aeneas.Data.ListN.ListN_length bits.list
    have hbound := bits.bound
    simp only [List.length_drop]
    omega)

@[simp] theorem dropSlice_val (bits : Slice Std.I64) (i : ℕ) :
    (dropSlice bits i).val = bits.val.drop i := by
  simp [dropSlice]

def consSlice (x y : Std.I64) (bits : Slice Std.I64)
    (h : bits.val.length + 2 ≤ Std.Usize.max) : Slice Std.I64 :=
  mkSlice (x :: y :: bits.val) (by
    simp only [List.length_cons]
    omega)

@[simp] theorem consSlice_val (x y : Std.I64) (bits : Slice Std.I64)
    (h : bits.val.length + 2 ≤ Std.Usize.max) :
    (consSlice x y bits h).val = x :: y :: bits.val := by
  simp [consSlice]

def blocksFrom (start : ℕ) : List Std.I64 → List (ℕ × ℕ)
  | [] => []
  | [_] => [(start, 1)]
  | a :: b :: rest =>
      if a.val = 0 then
        (start, 1) :: blocksFrom (start + 1) (b :: rest)
      else
        (start, 2) :: blocksFrom (start + 2) rest

def blocks (l : List Std.I64) : List (ℕ × ℕ) := blocksFrom 0 l

def finalBlock (l : List Std.I64) : Option (ℕ × ℕ) := (blocks l).reverse.head?

def EndsWithOneBitBlock (l : List Std.I64) (n : ℕ) : Prop :=
  finalBlock l = some (n - 1, 1)

def EndsWithTwoBitBlock (l : List Std.I64) (n : ℕ) : Prop :=
  finalBlock l = some (n - 2, 2)

/-- The function returns a result r (it does not fail). Let k be the unique integer with 0 <= k <= n-1 such that bits[j] = 1 for every j with n-1-k <= j <= n-2, and either n-1-k = 0 or bits[n-2-k] = 0; this k is the length of the maximal contiguous suffix of 1s immediately before the final 0. Then r = true if and only if k is even. Equivalently, in the unique decomposition of the whole array into contiguous blocks each equal to [0], [1,0], or [1,1], r = true exactly when the final block is the one-bit block [0] at index n-1, and r = false exactly when the final block is the two-bit block [1,0] at indices n-2 and n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_1 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ suffixOnesLen bits.val % 2 = 0) ∧
      (r = true ↔ EndsWithOneBitBlock bits.val n) ∧
      (r = false ↔ EndsWithTwoBitBlock bits.val n) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ suffixOnesLen bits.val % 2 = 0) ∧
      (r = true ↔ EndsWithOneBitBlock bits.val n) ∧
      (r = false ↔ EndsWithTwoBitBlock bits.val n)) := by
  sorry

/-- The function returns a result r and does not fail (no panic, overflow, out-of-bounds access, or other failure) for every input satisfying the preconditions.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_2 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r) := by
  sorry

/-- The function returns true.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n = 1. -/
theorem spec_3 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : n = 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : n = 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = true) := by
  sorry

/-- The function returns false.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 2, bits[n-2] = 1, and (n = 2 or bits[n-3] = 0). -/
theorem spec_4 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (hpenult : bitAt bits.val (n - 2) = some 1)
    (hprev : n = 2 ∨ bitAt bits.val (n - 3) = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = false :=
  Aegis.IsOneBitCharacter.Correction.spec_4_aux bits n hlen hpos hle hbits hlast hn
    hpenult hprev

theorem spec_4_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (hpenult : bitAt bits.val (n - 2) = some 1)
    (hprev : n = 2 ∨ bitAt bits.val (n - 3) = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧ r = false) := by
  sorry

/-- The function returns true if and only if n is odd.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. For every i with 0 <= i < n-1, bits[i] = 1. -/
theorem spec_5 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hall : ∀ i, i < n - 1 → bitAt bits.val i = some 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      (r = true ↔ n % 2 = 1)) := by
  sorry

/-- Let s be the slice bits[1..n) (indices 1 through n-1). The value returned by the function on bits equals the value returned by the function on s.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 2 and bits[0] = 0. -/
theorem spec_6 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (h0 : bitAt bits.val 0 = some 0) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 1) = ok r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 2 ≤ n)
    (h0 : bitAt bits.val 0 = some 0), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 1) = ok r) := by
  sorry

/-- Let s be the slice bits[2..n) (indices 2 through n-1). The value returned by the function on bits equals the value returned by the function on s.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n >= 3 and bits[0] = 1. -/
theorem spec_7 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 3 ≤ n)
    (h0 : bitAt bits.val 0 = some 1) :
    ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 2) = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hn : 3 ≤ n)
    (h0 : bitAt bits.val 0 = some 1), ∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
      Aegis.IsOneBitCharacter.is_one_bit_character (dropSlice bits 2) = ok r) := by
  sorry

/-- For each c in {[1,0], [1,1]}, let bits' be the concatenation c ++ bits, so len(bits') = n+2, bits'[0] = 1, bits'[1] = c[1], and bits'[i+2] = bits[i] for 0 <= i < n. The value returned by the function on bits' equals the value returned by the function on bits.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. n <= 998. -/
theorem spec_8 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hbound : n ≤ 998) :
    (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 0#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) ∧
      (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 1#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0)
    (hbound : n ≤ 998), (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 0#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r) ∧
      (∃ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r ∧
        Aegis.IsOneBitCharacter.is_one_bit_character
          (consSlice 1#i64 1#i64 bits (by
            have hmax : (1002 : ℕ) ≤ Std.Usize.max := by scalar_tac
            omega)) = ok r)) := by
  sorry

/-- Whenever the function returns false, n >= 2, bits[n-2] = 1, and in the unique decomposition of bits into blocks [0], [1,0], [1,1], the final block is the two-bit block [1,0] occupying indices n-2 and n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_9 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = false →
      2 ≤ n ∧ bitAt bits.val (n - 2) = some 1 ∧ EndsWithTwoBitBlock bits.val n := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = false →
      2 ≤ n ∧ bitAt bits.val (n - 2) = some 1 ∧ EndsWithTwoBitBlock bits.val n) := by
  sorry

/-- Whenever the function returns true, in the unique decomposition of bits into blocks [0], [1,0], [1,1], the final block is the one-bit block [0] occupying index n-1.
  Preconditions: Let n = len(bits). 1 <= n <= 1000. For every i with 0 <= i < n, bits[i] is either 0 or 1. bits[n-1] = 0. -/
theorem spec_10 (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0) :
    ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = true →
      EndsWithOneBitBlock bits.val n := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (bits : Slice Std.I64) (n : ℕ)
    (hlen : bits.val.length = n) (hpos : 1 ≤ n) (hle : n ≤ 1000)
    (hbits : ∀ i, i < n → bitAt bits.val i = some 0 ∨ bitAt bits.val i = some 1)
    (hlast : bitAt bits.val (n - 1) = some 0), ∀ r, Aegis.IsOneBitCharacter.is_one_bit_character bits = ok r → r = true →
      EndsWithOneBitBlock bits.val n) := by
  sorry

end AegisSpec.IsOneBitCharacter
