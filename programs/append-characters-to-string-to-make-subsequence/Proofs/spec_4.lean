import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_4` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AppendCharacters.Helpers

/-!
Helper lemmas for proving the specifications of `Aegis.AppendCharacters.append_characters`.
This module develops the operational behaviour of the two loops used by the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.AppendCharacters

namespace AegisSpec.AppendCharacters.Helpers

noncomputable def mkI64 (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) : Std.I64 :=
  Aeneas.Std.IScalar.ofIntCore x h

@[simp] lemma mkI64_val (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (mkI64 x h).val = x := by
  unfold mkI64
  exact Aeneas.Std.IScalar.ofInt_val_eq h

-- injectivity of ok for the coinductive Result type
open Data.Coinductive in
lemma result_ok_inj {α : Type} (a b : α) (h : (ok a : Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result.ok ITree.ret ITree.fold at h
  have h1 : (CoInd.fold (ITreeF RustEffect α) (ITreeF.ret a)).approx 1
      = (CoInd.fold (ITreeF RustEffect α) (ITreeF.ret b)).approx 1 := by
    rw [h]
  simp only [CoInd.fold, PF.map] at h1
  injection h1 with h2

-- tryMk ok when in bounds
lemma tryMk_I64_ok (x : ℤ) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.tryMk (ty := IScalarTy.I64) x = ok (mkI64 x h) := by
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 x = true := by
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  conv_lhs => unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt mkI64
  rw [dif_pos hb]
  rfl

-- add one spec
lemma add_one_spec (r : Std.I64) (h1 : -2 ^ (IScalarTy.I64.numBits - 1) ≤ r.val + 1)
    (h2 : r.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
    r + 1#i64 = ok (mkI64 (r.val + 1) ⟨h1, h2⟩) := by
  show Aeneas.Std.IScalar.add r (1#i64) = _
  unfold Aeneas.Std.IScalar.add
  have hcast : ((1#i64 : Std.I64) : ℤ) = 1 := rfl
  rw [hcast]
  exact tryMk_I64_ok (↑r + 1) ⟨h1, h2⟩

-- loop unfold lemma
lemma loop_unfold {α β : Type} [Nonempty β] (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x; match r with
        | cont x => Aeneas.Std.loop body x
        | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

-- loop1 recursion equation
lemma loop1_rec (m : Std.Usize) (j : Std.Usize) (r : Std.I64) :
    append_characters_loop1 m j r =
      append_characters_loop1.body m j r >>= (fun x => match x with
        | cont x => append_characters_loop1 m x.1 x.2
        | done x => ok x) := by
  conv_lhs => rw [append_characters_loop1.eq_1]
  conv_lhs => rw [loop_unfold (fun x => match x with
    |(j1, result1) => append_characters_loop1.body m j1 result1) (j, r)]
  dsimp only
  congr 1
  funext z
  cases z with
  | cont z => rfl
  | done z => rfl

lemma loop1_body_lt (m j : Std.Usize) (r : Std.I64) (hj : j < m) :
    append_characters_loop1.body m j r =
      (r + 1#i64) >>= fun result1 => (j + 1#usize) >>= fun j1 => ok (cont (j1, result1)) := by
  unfold append_characters_loop1.body
  rw [if_pos hj]
  rfl

lemma loop1_body_ge (m j : Std.Usize) (r : Std.I64) (hj : ¬ j < m) :
    append_characters_loop1.body m j r = ok (done r) := by
  unfold append_characters_loop1.body
  rw [if_neg hj]

-- bounds for i64 val in our usage
lemma i64_bounds_aux (r : Std.I64) (hr : 0 ≤ r.val) (hk : (r.val + 1) < 2 ^ 63) :
    -2 ^ (IScalarTy.I64.numBits - 1) ≤ r.val + 1 ∧ r.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1) := by
  have hbits : IScalarTy.I64.numBits - 1 = 63 := rfl
  rw [hbits]
  constructor
  · have : (0 : ℤ) ≤ r.val + 1 := by linarith
    nlinarith [this]
  · linarith

lemma loop1_body_eq (m : Std.Usize) (j : Std.Usize) (r : Std.I64) (hjlt : j < m) :
    append_characters_loop1.body m j r =
      (r + 1#i64) >>= fun result1 => (j + 1#usize) >>= fun j1 => ok (cont (j1, result1)) := by
  rw [loop1_body_lt m j r hjlt]

-- value of j + 1#usize when no overflow
lemma usize_succ_ok (j : Std.Usize) (hb : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    j + 1#usize = ok (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb) := by
  unfold Aeneas.Std.instHAddUScalarResult Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
    Aeneas.Std.UScalar.tryMkOpt
  have hbound : (↑j : ℕ) + ↑(1#usize) < 2 ^ UScalarTy.Usize.numBits := by
    have hc : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by
      show UScalar.rMax UScalarTy.U32 = _
      exact UScalar.rMax_eq_pow_numBits UScalarTy.U32
    have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := by rfl
    have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
      show (32 : ℕ) ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    rw [h1]
    have hpow : (2:ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    omega
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos hbound]
  rfl

-- one unfolding step of loop1 when j < m
lemma loop1_step (m : Std.Usize) (j : Std.Usize) (r : Std.I64) (hjlt : j < m) :
    append_characters_loop1 m j r =
      (r + 1#i64) >>= fun result1 =>
        (j + 1#usize) >>= fun j1 => append_characters_loop1 m j1 result1 := by
  conv_lhs => rw [loop1_rec, loop1_body_eq m j r hjlt]
  rw [bind_assoc]
  simp_rw [bind_assoc, bind_tc_ok]

-- loop1 spec by induction on k = m - j
lemma loop1_spec (m : Std.Usize) :
    ∀ (k : Nat) (j : Std.Usize) (r : Std.I64),
      (j.val + k = m.val) → 0 ≤ r.val → r.val ≤ j.val → m.val < 2 ^ 63 → m.val ≤ 100000 →
      ∃ v : Std.I64, append_characters_loop1 m j r = ok v ∧ v.val = r.val + k := by
  intro k
  induction k with
  | zero =>
    intro j r hjm hr _ _ _
    refine ⟨r, ?_, by simp⟩
    have hjv : j.val = m.val := by simp only [Nat.add_zero] at hjm; exact hjm
    have hge : ¬ j < m := by
      intro hlt
      have := (UScalar.lt_equiv j m).mp hlt
      omega
    rw [loop1_rec]
    rw [loop1_body_ge m j r hge]
    simp
  | succ k ih =>
    intro j r hjm hr hrj hub hm_max
    have hjlt : j < m := by
      refine (UScalar.lt_equiv j m).mpr ?_
      omega
    rw [loop1_step m j r hjlt]
    have hjmle : j.val ≤ m.val := by omega
    have hbnd := i64_bounds_aux r hr (by
      have hm : (m.val : ℤ) < 2 ^ 63 := by exact_mod_cast hub
      have hrj' : (r.val : ℤ) ≤ j.val := by exact_mod_cast hrj
      have hjm' : (j.val : ℤ) ≤ m.val := by exact_mod_cast hjmle
      nlinarith)
    have hstep : (r + 1#i64) >>= (fun result1 => (j + 1#usize) >>= fun j1 =>
        append_characters_loop1 m j1 result1)
        = (j + 1#usize) >>= fun j1 =>
            append_characters_loop1 m j1 (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩) := by
      rw [add_one_spec r hbnd.1 hbnd.2]; exact bind_ok _ _
    rw [hstep]
    have hb : (j.val + 1) ≤ UScalar.cMax UScalarTy.Usize := by
      have hc : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by
        show UScalar.rMax UScalarTy.U32 = _
        exact UScalar.rMax_eq_pow_numBits UScalarTy.U32
      have hm : m.val ≤ 100000 := hm_max
      omega
    have hstep2 : (j + 1#usize) >>= (fun j1 => append_characters_loop1 m j1 (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩))
        = append_characters_loop1 m (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb) (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩) := by
      rw [usize_succ_ok j hb]; exact bind_ok _ _
    rw [hstep2]
    have hval : (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩).val = r.val + 1 := mkI64_val _ _
    have hj1'val : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb).val = j.val + 1 := rfl
    have hjm' : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb).val + k = m.val := by
      rw [hj1'val]; omega
    have hr'0 : 0 ≤ (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩).val := by rw [hval]; omega
    have hr'j : (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩).val ≤ (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb).val := by
      rw [hval, hj1'val]; omega
    obtain ⟨v, hv1, hv2⟩ := ih (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb)
      (mkI64 (r.val + 1) ⟨hbnd.1, hbnd.2⟩) hjm' hr'0 hr'j hub hm_max
    refine ⟨v, hv1, ?_⟩
    rw [hv2, hval]
    push_cast
    ring

-- loop0 recursion equation
lemma loop0_rec (s t : Slice Std.U8) (n m : Std.Usize) (i j : Std.Usize) :
    append_characters_loop0 s t n m i j =
      (do let r ← append_characters_loop0.body s t n m i j; match r with
        | cont ij => append_characters_loop0 s t n m ij.1 ij.2
        | done x => ok x) := by
  conv_lhs => rw [append_characters_loop0.eq_1]
  conv_lhs => rw [loop_unfold (fun x => append_characters_loop0.body s t n m x.1 x.2) (i, j)]
  dsimp only
  congr 1
  funext z
  cases z with
  | cont z => rfl
  | done z => rfl

-- body when i ≥ n: terminates with j
lemma loop0_body_done_i (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : ¬ i < n) :
    append_characters_loop0.body s t n m i j = ok (done j) := by
  unfold append_characters_loop0.body
  rw [if_neg hi]

-- body when i < n but j ≥ m: terminates with j
lemma loop0_body_done_j (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : i < n) (hj : ¬ j < m) :
    append_characters_loop0.body s t n m i j = ok (done j) := by
  unfold append_characters_loop0.body
  rw [if_pos hi, if_neg hj]

-- one step of loop0 when i ≥ n: terminates
lemma loop0_step_done_i (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : ¬ i < n) :
    append_characters_loop0 s t n m i j = ok j := by
  conv_lhs => rw [loop0_rec]
  rw [loop0_body_done_i s t n m i j hi]
  simp_rw [bind_ok]

-- one step of loop0 when i < n and j ≥ m: terminates
lemma loop0_step_done_j (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : i < n) (hj : ¬ j < m) :
    append_characters_loop0 s t n m i j = ok j := by
  conv_lhs => rw [loop0_rec]
  rw [loop0_body_done_j s t n m i j hi hj]
  simp_rw [bind_ok]

lemma index_usize_ok (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  conv_lhs => unfold Slice.index_usize
  rw [show s[i]? = some s.val[i.val] from List.getElem?_eq_getElem h]

lemma usize_succ_ok' (j : Std.Usize) (hb : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (f : Std.Usize → Result Std.Usize),
      (j + 1#usize) >>= f = f (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hb) := by
  intro f
  rw [usize_succ_ok j hb]; exact bind_ok _ _

-- one step of loop0 when i < n and j < m, in the equal-index case
lemma loop0_step_eq_i1i2 (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : i < n) (hj : j < m)
    (i1 i2 : Std.U8) (hsi : Slice.index_usize s i = ok i1) (hti : Slice.index_usize t j = ok i2)
    (h12 : i1 = i2) (j1 : Std.Usize) (hj1 : j + 1#usize = ok j1) (i3 : Std.Usize) (hi3 : i + 1#usize = ok i3) :
    append_characters_loop0 s t n m i j = append_characters_loop0 s t n m i3 j1 := by
  rw [loop0_rec]
  unfold append_characters_loop0.body
  rw [if_pos hi, if_pos hj]
  rw [hsi, hti]
  simp only [bind_ok, h12, if_true]
  rw [hj1, hi3]
  simp only [bind_ok]

-- one step of loop0 when i < n and j < m, in the distinct-index case
lemma loop0_step_ne_i1i2 (s t : Slice Std.U8) (n m i j : Std.Usize) (hi : i < n) (hj : j < m)
    (i1 i2 : Std.U8) (hsi : Slice.index_usize s i = ok i1) (hti : Slice.index_usize t j = ok i2)
    (h12 : ¬ i1 = i2) (i3 : Std.Usize) (hi3 : i + 1#usize = ok i3) :
    append_characters_loop0 s t n m i j = append_characters_loop0 s t n m i3 j := by
  rw [loop0_rec]
  unfold append_characters_loop0.body
  rw [if_pos hi, if_pos hj]
  rw [hsi, hti]
  simp only [bind_ok, if_neg h12]
  rw [hi3]
  simp only [bind_ok]

lemma loop0_bound (s t : Slice Std.U8) (n m : Std.Usize)
    (hn : n.val ≤ s.val.length) (hm : m.val ≤ t.val.length)
    (hn_max : n.val ≤ UScalar.cMax UScalarTy.Usize) (hm_max : m.val ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (d : Nat) (i j : Std.Usize), i.val ≤ s.val.length → j.val ≤ t.val.length →
      n.val ≤ i.val + d → j.val ≤ m.val →
      ∃ out : Std.Usize, append_characters_loop0 s t n m i j = ok out ∧ out.val ≤ m.val := by
  intro d
  induction d with
  | zero =>
    intro i j hin hsl htl hjm
    have hi : ¬ i < n := by
      intro hlt; have := (UScalar.lt_equiv i n).mp hlt; omega
    exact ⟨j, loop0_step_done_i s t n m i j hi, hjm⟩
  | succ d ih =>
    intro i j hin hsl htl hjm
    by_cases hi : i < n
    · by_cases hj : j < m
      · have hisl : i.val < s.val.length := by
          have := (UScalar.lt_equiv i n).mp hi; omega
        have hjtl : j.val < t.val.length := by
          have := (UScalar.lt_equiv j m).mp hj; omega
        cases hsi : Slice.index_usize s i with
        | ret i1 =>
          cases hsj : Slice.index_usize t j with
          | ret i2 =>
            by_cases h12 : i1 = i2
            · have hjbnd : j.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
                have := (UScalar.lt_equiv j m).mp hj; omega
              have hibnd : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
                have := (UScalar.lt_equiv i n).mp hi; omega
              rw [loop0_step_eq_i1i2 s t n m i j hi hj i1 i2 hsi hsj h12
                (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hjbnd)
                (usize_succ_ok j hjbnd)
                (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd)
                (usize_succ_ok i hibnd)]
              have hjm' : j.val < m.val := by have := (UScalar.lt_equiv j m).mp hj; omega
              have hjle : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hjbnd).val ≤ m.val := by
                show j.val + 1 ≤ m.val; omega
              have hni : n.val ≤ (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd).val + d := by
                show n.val ≤ (i.val + 1) + d; omega
              have hisl3 : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd).val ≤ s.val.length := by
                show i.val + 1 ≤ s.val.length; have := (UScalar.lt_equiv i n).mp hi; omega
              have hjtl3 : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hjbnd).val ≤ t.val.length := by
                show j.val + 1 ≤ t.val.length; omega
              exact ih (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd)
                (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (j.val + 1) hjbnd) hisl3 hjtl3 hni hjle
            · have hibnd : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by
                have := (UScalar.lt_equiv i n).mp hi; omega
              rw [loop0_step_ne_i1i2 s t n m i j hi hj i1 i2 hsi hsj h12
                (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd)
                (usize_succ_ok i hibnd)]
              have hni : n.val ≤ (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd).val + d := by
                show n.val ≤ (i.val + 1) + d; omega
              have hisl3 : (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd).val ≤ s.val.length := by
                show i.val + 1 ≤ s.val.length; have := (UScalar.lt_equiv i n).mp hi; omega
              exact ih (Aeneas.Std.UScalar.ofNat (ty := UScalarTy.Usize) (i.val + 1) hibnd) j hisl3 hsl hni hjm
          | vis => rw [index_usize_ok t j hjtl] at hsj; exact absurd hsj (by simp)
          | div => rw [index_usize_ok t j hjtl] at hsj; exact absurd hsj (by simp)
        | vis => rw [index_usize_ok s i hisl] at hsi; exact absurd hsi (by simp)
        | div => rw [index_usize_ok s i hisl] at hsi; exact absurd hsi (by simp)
      · exact ⟨j, loop0_step_done_j s t n m i j hi hj, hjm⟩
    · exact ⟨j, loop0_step_done_i s t n m i j hi, hjm⟩

end AegisSpec.AppendCharacters.Helpers

end -- Aegis.AppendCharacters.Helpers

/-!
# Specifications of `Aegis.AppendCharacters.append_characters`

LeetCode problem `append-characters-to-string-to-make-subsequence`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.AppendCharacters

def isLowerByte (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122

def allLowerBytes (s : Slice Std.U8) : Prop := ∀ b ∈ s.val, isLowerByte b

def SubseqOf (p s : List Std.U8) : Prop :=
  ∃ f : Fin p.length → Fin s.length, StrictMono f ∧ ∀ j : Fin p.length, s.get (f j) = p.get j

/-- The function returns an I64 result r (it does not fail) and r = len(t) - k, where k is the largest integer with 0 <= k <= len(t) such that the prefix of t of length k is a subsequence of s. Here the prefix of t of length k is the sequence t[0],...,t[k-1] (empty when k=0), and it is a subsequence of s when there exist indices 0 <= i_0 < i_1 < ... < i_{k-1} < len(s) with s[i_j] = t[j] for every 0 <= j < k. Thus r is the minimum number of characters that must be appended to the end of s so that t becomes a subsequence of the extended string.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_1 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∃ r : Std.I64,
      Aegis.AppendCharacters.append_characters s t = ok r ∧
        ∃ k : Nat,
          k ≤ t.val.length ∧
            SubseqOf (t.val.take k) s.val ∧
              (∀ k' : Nat, k' ≤ t.val.length → SubseqOf (t.val.take k') s.val → k' ≤ k) ∧
                r.val = (t.val.length : Int) - (k : Int) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∃ r : Std.I64,
      Aegis.AppendCharacters.append_characters s t = ok r ∧
        ∃ k : Nat,
          k ≤ t.val.length ∧
            SubseqOf (t.val.take k) s.val ∧
              (∀ k' : Nat, k' ≤ t.val.length → SubseqOf (t.val.take k') s.val → k' ≤ k) ∧
                r.val = (t.val.length : Int) - (k : Int)) := by
  sorry

/-- For every input satisfying the preconditions, the call append_characters s t returns some I64 result r and does not fail, in particular without overflow, out-of-bounds access, or panic.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_2 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∃ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∃ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies 0 <= r.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_3 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r → 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r → 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies r <= len(t), interpreting len(t) as an integer.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_4 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      r.val ≤ (t.val.length : Int) := by
  intro r hr
  -- bounds on lengths
  have hsn : (Slice.len s).val = s.val.length := rfl
  have htn : (Slice.len t).val = t.val.length := rfl
  have hn_max : (Slice.len s).val ≤ UScalar.cMax UScalarTy.Usize := by
    have hc : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by
      show UScalar.rMax UScalarTy.U32 = _
      exact UScalar.rMax_eq_pow_numBits UScalarTy.U32
    rw [hsn]; omega
  have hm_max : (Slice.len t).val ≤ UScalar.cMax UScalarTy.Usize := by
    have hc : UScalar.cMax UScalarTy.Usize = 2 ^ 32 - 1 := by
      show UScalar.rMax UScalarTy.U32 = _
      exact UScalar.rMax_eq_pow_numBits UScalarTy.U32
    rw [htn]; omega
  -- loop0 starting from 0,0 terminates with out ≤ m
  obtain ⟨out, hout, outle⟩ :=
    AegisSpec.AppendCharacters.Helpers.loop0_bound s t (Slice.len s) (Slice.len t)
      (by simp) (by simp) hn_max hm_max (Slice.len s).val (0#usize) (0#usize)
      (by simp) (by simp) (by simp) (by simp)
  -- reduce append_characters to loop1 on out
  have hreduce : Aegis.AppendCharacters.append_characters s t
      = Aegis.AppendCharacters.append_characters_loop1 (Slice.len t) out (0#i64) := by
    unfold Aegis.AppendCharacters.append_characters
    simp only [hout, bind_ok]
  rw [hreduce] at hr
  -- apply loop1 spec with k = m - out
  have hm_lt : (Slice.len t).val < 2 ^ 63 := by
    have : (Slice.len t).val ≤ 100000 := by rw [htn]; exact ht_max
    omega
  have hm_max' : (Slice.len t).val ≤ 100000 := by rw [htn]; exact ht_max
  obtain ⟨v, hv1, hv2⟩ :=
    AegisSpec.AppendCharacters.Helpers.loop1_spec (Slice.len t)
      ((Slice.len t).val - out.val) out (0#i64) (by omega) (by simp) (by simp) hm_lt hm_max'
  -- hr and hv1 are both computations of loop1 m out 0
  have hrv : r = v :=
    AegisSpec.AppendCharacters.Helpers.result_ok_inj r v (hr.symm.trans hv1)
  have hval0 : (0#i64 : Std.I64).val = 0 := rfl
  have hrval : r.val = (Slice.len t).val - out.val := by
    rw [hrv, hv2, hval0]
    omega
  -- conclude
  show (r.val : Int) ≤ (t.val.length : Int)
  rw [hrval]
  have hle : out.val ≤ (Slice.len t).val := outle
  have hfin : ((Slice.len t).val - out.val : Nat) ≤ t.val.length := by
    rw [← htn]; omega
  exact_mod_cast hfin

theorem spec_4_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      r.val ≤ (t.val.length : Int)) := by
  sorry

/-- Whenever the function returns a result r, the integer r satisfies r >= max(0, len(t) - len(s)).
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_5 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      max (0 : Int) ((t.val.length : Int) - (s.val.length : Int)) ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      max (0 : Int) ((t.val.length : Int) - (s.val.length : Int)) ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r = 0 if and only if t is a subsequence of s, that is, if and only if there exist indices 0 <= i_0 < i_1 < ... < i_{len(t)-1} < len(s) with s[i_j] = t[j] for every 0 <= j < len(t).
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_6 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      (r.val = 0 ↔ SubseqOf t.val s.val) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      (r.val = 0 ↔ SubseqOf t.val s.val)) := by
  sorry

/-- Whenever the function returns a result r, define k = len(t) - r as an integer. Then 0 <= k <= len(t), and the sequence t[0],...,t[k-1] (empty when k=0) is a subsequence of s, meaning there exist indices 0 <= i_0 < i_1 < ... < i_{k-1} < len(s) with s[i_j] = t[j] for every 0 <= j < k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_7 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧ SubseqOf (t.val.take k) s.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧ SubseqOf (t.val.take k) s.val) := by
  sorry

/-- Whenever the function returns a result r, define k = len(t) - r. Then 0 <= k <= len(t), and t is a subsequence of the concatenation of s with the suffix t[k], t[k+1], ..., t[len(t)-1]; that is, appending that suffix of length r to s makes t a subsequence.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_8 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧
            SubseqOf t.val (s.val ++ t.val.drop k) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∃ k : Nat,
        k ≤ t.val.length ∧
          (k : Int) = (t.val.length : Int) - r.val ∧
            SubseqOf t.val (s.val ++ t.val.drop k)) := by
  sorry

/-- Whenever the function returns a result r, for every byte array u with len(u) < r, t is not a subsequence of the concatenation of s followed by u; equivalently, there do not exist indices 0 <= i_0 < ... < i_{len(t)-1} < len(s)+len(u) selecting t[0],...,t[len(t)-1] in order from s followed by u.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_9 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ u : Slice Std.U8,
        (u.val.length : Int) < r.val → ¬ SubseqOf t.val (s.val ++ u.val) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ u : Slice Std.U8,
        (u.val.length : Int) < r.val → ¬ SubseqOf t.val (s.val ++ u.val)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 0 <= k <= len(t), if the sequence t[0],...,t[k-1] (empty for k=0) is a subsequence of s, then r <= len(t) - k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_10 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → SubseqOf (t.val.take k) s.val →
        r.val ≤ (t.val.length : Int) - (k : Int) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → SubseqOf (t.val.take k) s.val →
        r.val ≤ (t.val.length : Int) - (k : Int)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 0 <= k <= len(t), if the sequence t[0],...,t[k-1] (empty for k=0) is not a subsequence of s, then r > len(t) - k.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_11 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → ¬ SubseqOf (t.val.take k) s.val →
        (t.val.length : Int) - (k : Int) < r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ r : Std.I64, Aegis.AppendCharacters.append_characters s t = ok r →
      ∀ k : Nat, k ≤ t.val.length → ¬ SubseqOf (t.val.take k) s.val →
        (t.val.length : Int) - (k : Int) < r.val) := by
  sorry

/-- For every byte slice v satisfying 1 <= len(v) <= 100000, every byte of v in 97..122, and such that s is a prefix of v (len(v) >= len(s) and v[i] = s[i] for every 0 <= i < len(s)), if append_characters s t returns r_s and append_characters v t returns r_v, then r_v <= r_s.
  Preconditions: s and t are byte slices representing nonempty strings of lowercase English letters: 1 <= len(s) <= 100000, 1 <= len(t) <= 100000, every byte of s and t is in the range 97..122. -/
theorem spec_12 (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t) :
    ∀ v : Slice Std.U8,
      1 ≤ v.val.length →
        v.val.length ≤ 100000 →
          allLowerBytes v →
            List.IsPrefix s.val v.val →
              ∀ r_s r_v : Std.I64,
                Aegis.AppendCharacters.append_characters s t = ok r_s →
                  Aegis.AppendCharacters.append_characters v t = ok r_v → r_v.val ≤ r_s.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (s t : Slice Std.U8)
    (hs_len : 1 ≤ s.val.length) (hs_max : s.val.length ≤ 100000) (hs_lower : allLowerBytes s)
    (ht_len : 1 ≤ t.val.length) (ht_max : t.val.length ≤ 100000) (ht_lower : allLowerBytes t), ∀ v : Slice Std.U8,
      1 ≤ v.val.length →
        v.val.length ≤ 100000 →
          allLowerBytes v →
            List.IsPrefix s.val v.val →
              ∀ r_s r_v : Std.I64,
                Aegis.AppendCharacters.append_characters s t = ok r_s →
                  Aegis.AppendCharacters.append_characters v t = ok r_v → r_v.val ≤ r_s.val) := by
  sorry

end AegisSpec.AppendCharacters
