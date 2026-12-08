import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_3` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AppendCharacters.SpecHelpers

/-!
Helper lemmas for the specification of `append_characters`.

These develop a characterisation of the two loops used in
`Aegis.AppendCharacters.append_characters`, in particular that the first loop
(loop1) returns a non-negative integer when it returns at all.
-/

open Aeneas.Std Aegis.AppendCharacters

set_option maxHeartbeats 1000000



namespace Aegis.AppendCharacters.SpecHelpers

/-- Injectivity of the `ok` constructor on Aeneas `Result`. -/
theorem result_ok_inj {α : Type} {a b : α}
    (h : (Result.ok a : Aeneas.Std.Result α) = Result.ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact Aeneas.Data.Coinductive.ret_inj.mp h

open Aeneas.Std in
/-- Characterisation of `Slice.index_usize`: it returns `ok` of the byte when the
index is in bounds, and `fail` otherwise. -/
theorem index_usize_cases {α : Type} (v : Slice α) (i : Aeneas.Std.Usize) :
    (∃ x, Slice.index_usize v i = Result.ok x) ∨
      (∃ e, Slice.index_usize v i = Result.fail e) := by
  unfold Slice.index_usize
  rcases h : v[i]? with _ | x
  · right; exact ⟨Error.arrayOutOfBounds, rfl⟩
  · left; exact ⟨x, rfl⟩

/-! ### Arithmetic of the scalar `+1` operation -/

/-- The value of `ofIntCore y` is `y`, provided `y` is non-negative and fits. -/
theorem ofIntCore_val (y : ℤ) (hy0 : 0 ≤ y)
    (h : -2 ^ (64 - 1) ≤ y ∧ y < 2 ^ (64 - 1)) :
    ((Aeneas.Std.IScalar.ofIntCore y h : Aeneas.Std.I64)).val = y := by
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  have hy2 : y < 2 ^ 64 := by norm_num at h ⊢; omega
  have hmod : y % 2 ^ Aeneas.Std.IScalarTy.I64.numBits = y :=
    Int.emod_eq_of_lt hy0 hy2
  simp only [hmod]
  unfold BitVec.toInt
  have h2 : (⟨y.toNat, by omega⟩ : BitVec 64).toNat = y.toNat := rfl
  simp only [h2]
  have hlt : 2 * y.toNat < 2 ^ Aeneas.Std.IScalarTy.I64.numBits := by
    show 2 * y.toNat < 2 ^ 64
    omega
  rcases Nat.lt_or_ge (2 * y.toNat) (2 ^ Aeneas.Std.IScalarTy.I64.numBits) with hcase | hcase
  · rw [if_pos hcase]; omega
  · rw [if_neg (by omega)]; exact absurd hlt (by omega)

/-- The scalar `x + 1#i64` equals `ok (ofIntCore (x.val+1))` when no overflow. -/
theorem add_one_ok (x : Aeneas.Std.I64)
    (h0 : 0 ≤ x.val) (h1 : x.val + 1 ≤ 2^63 - 1) :
    x + 1#i64 = Result.ok (Aeneas.Std.IScalar.ofIntCore (x.val + 1)
      ⟨by simp; omega, by simp; omega⟩) := by
  have heq : x + 1#i64
      = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + 1) := rfl
  rw [heq]
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (by rw [decide_eq_true_eq]; constructor <;> simp <;> omega)]
  rfl

/-- The value of the result of `x + 1#i64` is `x.val + 1`. -/
theorem add_one_val (x : Aeneas.Std.I64)
    (h0 : 0 ≤ x.val) (h1 : x.val + 1 ≤ 2^63 - 1) :
    ((Aeneas.Std.IScalar.ofIntCore (x.val + 1)
      ⟨by simp; omega, by simp; omega⟩ : Aeneas.Std.I64)).val = x.val + 1 := by
  have hb : -2 ^ (64 - 1) ≤ (x.val + 1 : ℤ) ∧ (x.val + 1 : ℤ) < 2 ^ (64 - 1) := by
    constructor <;> simp <;> omega
  have := ofIntCore_val (x.val + 1) (by omega) hb
  simpa using this

/-- Combined spec for the add-one step on I64. -/
theorem add_one_spec (x : Aeneas.Std.I64)
    (h0 : 0 ≤ x.val) (h1 : x.val + 1 ≤ 2^63 - 1) :
    ∃ y : Aeneas.Std.I64, x + 1#i64 = Result.ok y ∧ 0 ≤ y.val ∧ y.val = x.val + 1 := by
  refine ⟨Aeneas.Std.IScalar.ofIntCore (x.val + 1) ⟨by simp; omega, by simp; omega⟩, ?_, ?_, ?_⟩
  · exact add_one_ok x h0 h1
  · have := add_one_val x h0 h1; omega
  · exact add_one_val x h0 h1

/-! ### Arithmetic of the scalar `+1` operation on `Usize` -/

theorem uscalar_ofNatCore_val (y : ℕ) (h : y < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ((Aeneas.Std.UScalar.ofNatCore y h : Aeneas.Std.Usize)).val = y := by
  unfold Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalar.val BitVec.toNat
  rfl

theorem uscalar_add_one_ok (j : Aeneas.Std.Usize)
    (h1 : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    j + 1#usize = Result.ok (Aeneas.Std.UScalar.ofNatCore (j.val + 1) (by omega)) := by
  have heq : j + 1#usize
      = Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (j.val + 1) := rfl
  rw [heq]
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by rw [decide_eq_true_eq]; omega)]
  rfl

theorem uscalar_add_one_val (j : Aeneas.Std.Usize)
    (h1 : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ((Aeneas.Std.UScalar.ofNatCore (j.val + 1) (by omega) : Aeneas.Std.Usize)).val = j.val + 1 := by
  apply uscalar_ofNatCore_val

/-! ### Loop characterisation -/

/-- One iteration of `loop1` when `j < m`: both scalar increments succeed and
the recursive call is made with the incremented indices. -/
theorem loop1_step (m : Aeneas.Std.Usize) (j : Aeneas.Std.Usize) (result : Aeneas.Std.I64)
    (hj : j < m) (hm : m.val ≤ 100000) (h0 : 0 ≤ result.val) (h1 : result.val + 1 ≤ 2^63 - 1) :
    append_characters_loop1 m j result =
      (do let result1 ← result + 1#i64
          let j1 ← j + 1#usize
          append_characters_loop1 m j1 result1) := by
  have hjb : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
      Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
    have hjm : j.val < 100000 := by have : j.val < m.val := hj; omega
    rw [hnb]; omega
  rw [append_characters_loop1, Aeneas.Std.loop.eq_1]
  simp only [append_characters_loop1.body, hj, if_true]
  rw [add_one_ok result h0 h1,
      show j + 1#usize = Result.ok (Aeneas.Std.UScalar.ofNatCore (j.val + 1) (by omega)) from
        uscalar_add_one_ok j hjb]
  simp only [bind_ok]
  rfl

/-- Invariant for `loop1`: for `d` remaining steps with `(j:ℕ) + d = m`, the
loop returns a value whose integer value is `result.val + d`, is non-negative,
and `result.val ≤ m`. -/
theorem loop1_inv (m : Aeneas.Std.Usize) (hm : m.val ≤ 100000) :
    ∀ (c : ℕ) (d : ℕ) (j : Aeneas.Std.Usize) (result : Aeneas.Std.I64),
      (j : ℕ) + d = m → result.val + c = (j : ℕ) → 0 ≤ result.val →
      ∃ v : Aeneas.Std.I64,
        append_characters_loop1 m j result = Result.ok v ∧ 0 ≤ v.val ∧
          v.val = result.val + d := by
  intro c d
  induction d with
  | zero =>
    intro j result h hrel hr0
    have hjm : j = m := by
      apply UScalar.val_eq_imp_iff.mpr
      omega
    refine ⟨result, ?_, hr0, ?_⟩
    · rw [append_characters_loop1, Aeneas.Std.loop.eq_1]
      simp only [append_characters_loop1.body, hjm, lt_irrefl, ite_false]
      exact bind_tc_ok (ControlFlow.done result) _
    · show result.val = result.val + ((0 : ℕ) : ℤ)
      simp
  | succ k ih =>
    intro j result h hrel hr0
    have hjlt : j < m := by
      have : (j:ℕ) < (m:ℕ) := by omega
      exact (Aeneas.Bvify.Usize.lt_bv j m).mpr this
    -- bounds for the two increments
    have hres1 : result.val + 1 ≤ 2^63 - 1 := by
      -- result.val ≤ j.val ≤ m ≤ 100000
      have hjm : (j : ℕ) ≤ m.val := by omega
      have hjmZ : (j.val : ℤ) ≤ (m.val : ℤ) := by exact_mod_cast hjm
      have hm100000 : (m.val : ℤ) ≤ 100000 := by exact_mod_cast hm
      -- hrel : result.val + c = j.val  (in ℤ)
      have hrelZ : result.val + (c : ℤ) = (j.val : ℤ) := by exact_mod_cast hrel
      have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
      omega
    have hjb : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have hge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
        Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
      have hjm : j.val < 100000 := by have : j.val < m.val := hjlt; omega
      rw [hnb]; omega
    -- obtain the incremented scalars
    set jr : Aeneas.Std.I64 :=
      (add_one_spec result hr0 hres1).choose with hjr_def
    have hjreq : result + 1#i64 = Result.ok jr :=
      (add_one_spec result hr0 hres1).choose_spec.1
    have jrval : jr.val = result.val + 1 :=
      (add_one_spec result hr0 hres1).choose_spec.2.2
    set jq : Aeneas.Std.Usize :=
      Aeneas.Std.UScalar.ofNatCore (j.val + 1) (by omega) with hjq_def
    have hqeq : j + 1#usize = Result.ok jq :=
      uscalar_add_one_ok j hjb
    have jqval : jq.val = j.val + 1 :=
      uscalar_add_one_val j hjb
    -- rewrite the step
    rw [loop1_step m j result hjlt hm hr0 hres1]
    -- reduce the do block
    have hbody :
        (do let result1 ← result + 1#i64
            let j1 ← j + 1#usize
            append_characters_loop1 m j1 result1)
          = append_characters_loop1 m jq jr := by
      rw [hjreq, hqeq]; simp only [bind_ok]
    rw [hbody]
    -- apply IH at the new state, with the same constant c
    have hstep : (jq : ℕ) + k = m := by
      have hjqv : (jq : ℕ) = j.val + 1 := jqval
      omega
    have hrel' : jr.val + (c : ℤ) = (jq.val : ℤ) := by
      have hjqv : (jq : ℕ) = j.val + 1 := jqval
      have hjr : jr.val = result.val + 1 := jrval
      have hrelZ : result.val + (c : ℤ) = (j.val : ℤ) := by exact_mod_cast hrel
      omega
    have hr0' : 0 ≤ jr.val := by omega
    obtain ⟨v, hv1, hv2, hv3⟩ := ih jq jr hstep hrel' hr0'
    refine ⟨v, hv1, hv2, ?_⟩
    have hjr : jr.val = result.val + 1 := jrval
    omega

/-! ### Loop-zero characterisation -/

/-- `loop0` either fails or returns a value `≤ m`. -/
theorem loop0_inv (s : Slice Aeneas.Std.U8) (t : Slice Aeneas.Std.U8)
    (n m : Aeneas.Std.Usize) (hn : n.val ≤ 100000) (hm : m.val ≤ 100000) :
    ∀ (k : ℕ) (i : Aeneas.Std.Usize) (j : Aeneas.Std.Usize),
      (i : ℕ) + k = n → (j : ℕ) ≤ m.val →
      (∃ v, append_characters_loop0 s t n m i j = Result.ok v ∧ v.val ≤ m.val) ∨
        (∃ e, append_characters_loop0 s t n m i j = Result.fail e) := by
  intro k
  induction k with
  | zero =>
    intro i j hinj hjm
    -- i = n, so the body returns `done j` immediately
    have hin : ¬ i < n := by
      intro hlt
      have h1 : (i : ℕ) < n.val := hlt
      omega
    left
    refine ⟨j, ?_, hjm⟩
    rw [append_characters_loop0, Aeneas.Std.loop.eq_1]
    simp only [append_characters_loop0.body]
    rw [if_neg hin]
    exact bind_tc_ok (ControlFlow.done j) _
  | succ k ih =>
    intro i j hinj hjm
    rw [append_characters_loop0, Aeneas.Std.loop.eq_1]
    simp only [append_characters_loop0.body]
    by_cases hin : i < n
    · rw [if_pos hin]
      by_cases hjmlt : j < m
      · rw [if_pos hjmlt]
        -- bounds for the successor scalar `i + 1`
        have hib : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          have hge : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
            Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
          have hin' : i.val + 1 ≤ 100000 := by
            have : i.val < n.val := hin; omega
          have := hn
          have hlt : (100000 : ℕ) < 2 ^ 32 := by norm_num
          rw [hnb]; omega
        -- the two index reads, then recursion at (i+1, j1)
        rcases index_usize_cases s i with ⟨i1, h1⟩ | ⟨e, h1⟩
        · rcases index_usize_cases t j with ⟨i2, h2⟩ | ⟨e2, h2⟩
          · -- both succeed: compute j1 from the conditional
            rw [h1, h2]
            simp only [bind_ok]
            -- the successor scalar reduces to `ok (ofNatCore (i.val+1))`
            rw [show i + 1#usize = Result.ok (Aeneas.Std.UScalar.ofNatCore (i.val + 1)
              (by omega)) from uscalar_add_one_ok i hib]
            simp only [bind_ok]
            -- name the successor scalar
            set si : Aeneas.Std.Usize :=
              Aeneas.Std.UScalar.ofNatCore (i.val + 1) (by omega) with hsi_def
            have hsival : si.val = i.val + 1 := uscalar_add_one_val i hib
            -- the conditional result
            by_cases heq : i1 = i2
            · -- j1 = j + 1
              rw [if_pos heq]
              have hjb : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
                have hnb : Aeneas.Std.UScalarTy.Usize.numBits = System.Platform.numBits := rfl
                have hge : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
                  Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits
                have hjm' : j.val < 100000 := by have : j.val < m.val := hjmlt; omega
                have := hm
                have hlt : (100000 : ℕ) < 2 ^ 32 := by norm_num
                rw [hnb]; omega
              rw [show j + 1#usize = Result.ok (Aeneas.Std.UScalar.ofNatCore (j.val + 1) hjb)
                from uscalar_add_one_ok j hjb]
              simp only [bind_ok]
              -- recursion at (ofNatCore (i.val+1), ofNatCore (j.val+1))
              set sj : Aeneas.Std.Usize :=
                Aeneas.Std.UScalar.ofNatCore (j.val + 1) hjb with hsj_def
              have hsjval : sj.val = j.val + 1 := uscalar_add_one_val j hjb
              have hstep : (si : ℕ) + k = n := by
                have hinj' : (i : ℕ) + (k + 1) = n := hinj
                omega
              have hjle : (sj : ℕ) ≤ m.val := by
                have hjm'' : (j : ℕ) < m.val := hjmlt
                omega
              have hih := ih si sj hstep hjle
              simp only [append_characters_loop0, append_characters_loop0.body] at hih
              exact hih
            · -- j1 = ok j
              rw [if_neg heq]
              simp only [bind_ok]
              have hstep : (si : ℕ) + k = n := by
                have hinj' : (i : ℕ) + (k + 1) = n := hinj
                omega
              have hjle : (j : ℕ) ≤ m.val := hjm
              have hih := ih si j hstep hjle
              simp only [append_characters_loop0, append_characters_loop0.body] at hih
              exact hih
          · rw [h1, h2]; right; simp only [bind_ok, bind_fail]; exact ⟨e2, rfl⟩
        · rw [h1]; right; simp only [bind_ok, bind_fail]; exact ⟨e, rfl⟩
      · rw [if_neg hjmlt]
        left; exact ⟨j, bind_tc_ok (ControlFlow.done j) _, hjm⟩
    · rw [if_neg hin]
      left; exact ⟨j, bind_tc_ok (ControlFlow.done j) _, hjm⟩

end Aegis.AppendCharacters.SpecHelpers

end -- Aegis.AppendCharacters.SpecHelpers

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
  intro r hr
  -- abbreviations for the lengths
  set n : Aeneas.Std.Usize := Slice.len s with hn_def
  set m : Aeneas.Std.Usize := Slice.len t with hm_def
  have hnval : n.val = s.val.length := rfl
  have hmval : m.val = t.val.length := rfl
  -- loop0 either returns ok j (with j ≤ m) or fails
  have hloop0 := Aegis.AppendCharacters.SpecHelpers.loop0_inv s t n m
    (by rw [hnval]; exact hs_max) (by rw [hmval]; exact ht_max)
    n.val 0#usize 0#usize (by simp) (Nat.zero_le _)
  -- unfold the top-level function
  have hfun : Aegis.AppendCharacters.append_characters s t
      = (do let j ← Aegis.AppendCharacters.append_characters_loop0 s t n m 0#usize 0#usize
            Aegis.AppendCharacters.append_characters_loop1 m j 0#i64) := rfl
  rcases hloop0 with ⟨j, hj0, hjle⟩ | ⟨e, hf0⟩
  · -- loop0 returned ok j; feed into loop1
    rw [hfun, hj0] at hr
    simp only [Aeneas.Std.bind_ok] at hr
    -- now hr : loop1 m j 0 = ok r
    obtain ⟨v, hv1, hv2, hv3⟩ :=
      Aegis.AppendCharacters.SpecHelpers.loop1_inv m (by rw [hmval]; exact ht_max)
        j.val (m.val - j.val) j 0#i64
        (by omega) (by simp) (by simp)
    -- loop1 m j 0 returns ok v with v.val = (0#i64).val + (m - j) = m - j ≥ 0
    have hzero : (0#i64 : Aeneas.Std.I64).val = 0 := rfl
    have hge : 0 ≤ m.val - j.val := by omega
    -- r = v
    have heq : (ok r : Aeneas.Std.Result Aeneas.Std.I64) = ok v := hr.symm.trans hv1
    have hrv : r = v := Aegis.AppendCharacters.SpecHelpers.result_ok_inj heq
    have hrval : r.val = ((m.val - j.val : ℕ) : ℤ) := by
      rw [hrv, hv3, hzero]; push_cast; omega
    rw [hrval]; exact_mod_cast hge
  · -- loop0 fails: then the whole function fails, contradicting hr
    rw [hfun, hf0] at hr
    simp only [Aeneas.Std.bind_fail] at hr
    exact absurd hr (by simp)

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
  sorry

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
