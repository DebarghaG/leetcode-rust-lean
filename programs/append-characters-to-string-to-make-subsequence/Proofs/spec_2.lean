import Aegis.AppendCharacters.Code.Funs

/-
Proof of `spec_2` (append-characters-to-string-to-make-subsequence).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AppendCharTermination

open Aeneas Aeneas.Std Result

namespace Dev.AppendCharTermination

open Aegis.AppendCharacters



/-- Accessing an in-bounds index of a slice never fails. -/
theorem slice_getElem?_ne_none (s : Slice Std.U8) (i : Std.Usize)
    (h : i.val < (Slice.val s).length) : ∃ w, s[i]? = some w := by
  rw [show s[i]? = ((Slice.val s)[i.val]?) from rfl]
  exact ⟨_, List.getElem?_eq_getElem (l := Slice.val s) (i := i.val) h⟩

/-- Unfolding equation for loop0. -/
theorem loop0_unfold (s t : Slice Std.U8) (n m i j : Std.Usize) :
    append_characters_loop0 s t n m i j =
      ((append_characters_loop0.body s t n m i j) >>= fun r =>
          match r with
            | ControlFlow.cont x =>
                loop (fun x => match x with
                  | (i1, j1) => append_characters_loop0.body s t n m i1 j1) x
            | ControlFlow.done x => ok x) := by
  conv_lhs => unfold append_characters_loop0 loop
  dsimp only
  congr 1
  funext r
  cases r <;> rfl


open Std in
/-- Every value of `Usize` is strictly below `2 ^ numBits`. -/
theorem usize_lt_two_pow (i : Std.Usize) :
    i.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := i.bv.isLt

open Std in
/-- Adding `1` to a `Usize` whose successor stays below the modulus succeeds and
    has the expected value. -/
theorem usize_add_one_val (i : Std.Usize)
    (h : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ((i + 1#usize : Result Std.Usize)) = ok ⟨i.val + 1, h⟩ := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (i.val + (1#usize).val) = true := by
    have hone : (1#usize : Std.Usize).val = 1 := rfl
    show decide (i.val + (1#usize : Std.Usize).val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) = true
    rw [hone]
    exact decide_eq_true_eq.mpr h
  rw [dif_pos hb]
  rfl

open ControlFlow in
/-- Body in the all-true case reduces to `cont`. -/
theorem body_reduce_cont (s t : Slice Std.U8) (n m i j : Std.Usize)
    (hi : i < n) (hj : j < m)
    (hsi : ∃ w, s[i]? = some w) (hti : ∃ w, t[j]? = some w) :
    ∃ a b, append_characters_loop0.body s t n m i j = ok (cont (a, b)) ∧
      i.val < a.val ∧ a.val = i.val + 1 := by
  obtain ⟨ws, hws⟩ := hsi
  obtain ⟨wt, hwt⟩ := hti
  have hib : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h1 : i.val < n.val := hi
    have h2 : n.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := usize_lt_two_pow n
    omega
  have hjb : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have h1 : j.val < m.val := hj
    have h2 : m.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := usize_lt_two_pow m
    omega
  have hadd := usize_add_one_val i hib
  have hjadd := usize_add_one_val j hjb
  unfold append_characters_loop0.body
  rw [if_pos hi, if_pos hj]
  simp only [Slice.index_usize, hws, hwt]
  refine ⟨⟨i.val + 1, hib⟩, if ws = wt then (⟨j.val + 1, hjb⟩ : Std.Usize) else j, ?_, ?_⟩
  · -- the do-block reduces definitionally by binding `ok` values
    show (ok ws >>= fun i1 => ok wt >>= fun i2 =>
        (if i1 = i2 then j + 1#usize else ok j) >>= fun j1 =>
          (i + 1#usize) >>= fun i3 => ok (cont (i3, j1))) = _
    rw [bind_tc_ok, bind_tc_ok]
    by_cases hswt : ws = wt
    · rw [if_pos hswt, hadd, hjadd, bind_tc_ok, bind_tc_ok, if_pos hswt]
    · rw [if_neg hswt, hadd, bind_tc_ok, bind_tc_ok, if_neg hswt]
  · have h1 : ((⟨i.val + 1, hib⟩ : Std.Usize)).val = i.val + 1 := rfl
    refine ⟨?_, h1⟩
    show i.val < (⟨i.val + 1, hib⟩ : Std.Usize).val
    rw [h1]
    omega

open ControlFlow in
/-- Body when `¬ i < n` reduces to `done`. -/
theorem body_reduce_done_not_lt (s t : Slice Std.U8) (n m i j : Std.Usize)
    (hi : ¬ i < n) :
    append_characters_loop0.body s t n m i j = ok (done j) := by
  unfold append_characters_loop0.body
  rw [if_neg hi]

open ControlFlow in
/-- Body when `i < n` but `¬ j < m` reduces to `done`. -/
theorem body_reduce_done_not_lt2 (s t : Slice Std.U8) (n m i j : Std.Usize)
    (hi : i < n) (hj : ¬ j < m) :
    append_characters_loop0.body s t n m i j = ok (done j) := by
  unfold append_characters_loop0.body
  rw [if_pos hi, if_neg hj]

/-- Unfolding equation for loop1, with the continuation written using
    projections to avoid metavariable issues. -/
theorem loop1_unfold (m : Std.Usize) (j : Std.Usize)
    (result : Std.I64) :
    append_characters_loop1 m j result =
      ((append_characters_loop1.body m j result) >>= fun r =>
          match r with
            | ControlFlow.cont x =>
                append_characters_loop1 m x.1 x.2
            | ControlFlow.done x => ok x) := by
  conv_lhs => unfold append_characters_loop1 loop
  dsimp only
  congr 1
  funext r
  cases r <;> rfl

open ControlFlow in
/-- Loop 0 terminates for every start `(i, j)`. -/
theorem loop0_terminates (s t : Slice Std.U8) (n m : Std.Usize)
    (hn : n.val ≤ (Slice.val s).length) (hm : m.val ≤ (Slice.val t).length) :
    ∀ i j : Std.Usize, ∃ r : Std.Usize,
      append_characters_loop0 s t n m i j = ok r := by
  -- strong induction on the measure `n.val - i.val`
  have key : ∀ k : ℕ, ∀ i j : Std.Usize, n.val - i.val = k →
      ∃ r : Std.Usize, append_characters_loop0 s t n m i j = ok r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro i j hk
      subst hk
      by_cases hi : i < n
      · by_cases hj : j < m
        · -- recursive case
          obtain ⟨a, b, hbody, hlt, ha⟩ := body_reduce_cont s t n m i j hi hj
            (slice_getElem?_ne_none s i (by have h1 : i.val < n.val := hi; omega))
            (slice_getElem?_ne_none t j (by have h1 : j.val < m.val := hj; omega))
          rw [loop0_unfold, hbody]
          simp only [bind_tc_ok]
          -- the recursive call is on `(a, b)` with a strictly larger `i`, so smaller measure
          have hlt' : i.val < a.val := hlt
          have ha' : a.val = i.val + 1 := ha
          have hin : i.val < n.val := hi
          exact IH (n.val - a.val) (by omega) a b rfl
        · -- j not < m: done
          rw [loop0_unfold, body_reduce_done_not_lt2 s t n m i j hi hj]
          simp only [bind_tc_ok]
          exact ⟨j, rfl⟩
      · -- i not < n: done
        rw [loop0_unfold, body_reduce_done_not_lt s t n m i j hi]
        simp only [bind_tc_ok]
        exact ⟨j, rfl⟩
  intro i j
  exact key _ i j rfl

open Std in
/-- The bit-width of `I64` is 64. -/
theorem i64_numBits : Aeneas.Std.IScalarTy.I64.numBits = 64 := by
  native_decide

open Std in
theorem i64_numBits_std : Std.I64.numBits = 64 := by
  native_decide

open Std in
theorem i64_scalar_numBits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl

open Std in
/-- The value of the `I64` numeral `1`. -/
theorem i64_one_val : (1#i64 : Std.I64).val = 1 := rfl

open Std in
/-- The value of the `I64` numeral `0`. -/
theorem i64_zero_val : (0#i64 : Std.I64).val = 0 := rfl

open Std in
/-- Adding `1` to an `I64` whose successor is in range succeeds and has the
    expected value. -/
theorem i64_add_one_val (i : Std.I64)
    (h : 0 ≤ i.val ∧ i.val + 1 < 2 ^ 63) :
    ∃ r : Std.I64, (i + 1#i64 : Result Std.I64) = ok r ∧ r.val = i.val + 1 := by
  have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := i64_scalar_numBits
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (i.val + (1#i64).val) = true := by
    show decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ i.val + (1#i64).val ∧
        i.val + (1#i64).val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true
    rw [i64_one_val, hnb]
    refine decide_eq_true_eq.mpr ⟨?_, ?_⟩
    · omega
    · omega
  have hbnd : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ i.val + (1#i64).val ∧
      i.val + (1#i64).val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) :=
    decide_eq_true_eq.mp hb
  -- the addition equation
  have heq : (i + 1#i64 : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (i.val + (1#i64).val) hbnd) := by
    show Aeneas.Std.IScalar.add i (1#i64) = _
    unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    rw [dif_pos hb]
    rfl
  refine ⟨_, heq, ?_⟩
  show (Aeneas.Std.IScalar.ofIntCore (i.val + (1#i64).val) hbnd).val = i.val + 1
  have hpos : (0 : ℤ) ≤ i.val + 1 := by omega
  have hlt : i.val + 1 < 2 ^ 63 := by omega
  have key : ∀ (x : ℤ) (hpos : (0 : ℤ) ≤ x) (hlt : x < 2 ^ 63),
      ∀ (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧
        x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)),
      (Aeneas.Std.IScalar.ofIntCore x h).val = x := by
    intro x hpos hlt h
    show (Aeneas.Std.IScalar.ofIntCore x h).val = x
    unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
    rw [BitVec.toInt_ofFin]
    show (((((x % 2 ^ Aeneas.Std.IScalarTy.I64.numBits).toNat : ℤ)))).bmod
        (2 ^ Aeneas.Std.IScalarTy.I64.numBits) = x
    rw [hnb]
    have hx : (x % 2 ^ 64).toNat = x.toNat := by
      rw [Int.emod_eq_of_lt hpos (by norm_num; omega)]
    rw [hx]
    have hxto : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hpos
    rw [hxto]
    have hbmod : x.bmod (2 ^ 64) = x := by
      apply Int.bmod_eq_of_le <;> norm_num <;> omega
    exact hbmod
  rw [key (i.val + (1#i64).val) (by rw [i64_one_val]; omega) hlt hbnd, i64_one_val]

open ControlFlow in
/-- Loop 1 body in the all-true case reduces to `cont`. -/
theorem loop1_body_cont (m : Std.Usize) (j : Std.Usize) (result : Std.I64)
    (hj : j < m) (hres : (result + 1#i64 : Result Std.I64) = ok r1)
    (hadd : (j + 1#usize : Result Std.Usize) = ok j1) :
    append_characters_loop1.body m j result =
      ok (ControlFlow.cont (j1, r1)) := by
  unfold append_characters_loop1.body
  rw [if_pos hj, hres, hadd]
  show (ok r1 >>= fun result1 => (ok j1 >>= fun j1 => ok (cont (j1, result1)))) = _
  rw [bind_tc_ok, bind_tc_ok]

open ControlFlow in
/-- Loop 1 body when `¬ j < m` reduces to `done`. -/
theorem loop1_body_done (m : Std.Usize) (j : Std.Usize) (result : Std.I64)
    (hj : ¬ j < m) :
    append_characters_loop1.body m j result = ok (ControlFlow.done result) := by
  unfold append_characters_loop1.body
  rw [if_neg hj]

open ControlFlow in
/-- Loop 1 terminates for every start `(j, result)` with a bounded accumulator. -/
theorem loop1_terminates (m : Std.Usize) (hm : m.val ≤ 100000) :
    ∀ (j : Std.Usize) (result : Std.I64),
      0 ≤ result.val →
      result.val + (m.val - j.val) < 2 ^ 63 →
      ∃ r : Std.I64, append_characters_loop1 m j result = ok r := by
  have key : ∀ k : ℕ, ∀ (j : Std.Usize) (result : Std.I64),
      m.val - j.val = k →
      0 ≤ result.val →
      result.val + (m.val - j.val) < 2 ^ 63 →
      ∃ r : Std.I64, append_characters_loop1 m j result = ok r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro j result hk hpos hbound
      subst hk
      by_cases hj : j < m
      · -- recursive case
        have hjv : j.val < m.val := hj
        have hjb : j.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have h2 : m.val < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := usize_lt_two_pow m
          omega
        have hadd := usize_add_one_val j hjb
        have hnb : Aeneas.Std.IScalarTy.I64.numBits = 64 := i64_scalar_numBits
        have hreslt : result.val + 1 < 2 ^ 63 := by
          have hmle : (m.val : ℤ) ≤ 100000 := by exact_mod_cast hm
          omega
        obtain ⟨r1, hres, hr1⟩ := i64_add_one_val result ⟨hpos, hreslt⟩
        have hjm : j.val < m.val := hj
        have hr1v : r1.val = result.val + 1 := hr1
        have hnew : r1.val + (m.val - (j.val + 1)) <
            2 ^ 63 := by
          rw [hr1v]; omega
        obtain ⟨r2, hr2⟩ := IH (m.val - (j.val + 1)) (by omega) ⟨j.val + 1, hjb⟩ r1 rfl
          (by omega) hnew
        refine ⟨r2, ?_⟩
        have hbody := loop1_body_cont m j result hj hres hadd
        rw [loop1_unfold, hbody]
        simp only [bind_tc_ok]
        exact hr2
      · -- j not < m: done
        refine ⟨result, ?_⟩
        rw [loop1_unfold, loop1_body_done m j result hj]
        simp only [bind_tc_ok]
  intro j result hpos hbound
  exact key _ j result rfl hpos hbound

end Dev.AppendCharTermination

end -- Aegis.AppendCharTermination

open Aeneas Aeneas.Std Result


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
  unfold Aegis.AppendCharacters.append_characters
  simp only []
  obtain ⟨j, hj⟩ :=
    Dev.AppendCharTermination.loop0_terminates s t (Slice.len s) (Slice.len t)
      (le_refl _) (le_refl _) (0#usize) (0#usize)
  rw [hj]
  have hmle : (Slice.len t).val ≤ 100000 := ht_max
  have hm2 : (Slice.len t).val < 2 ^ 63 := by
    have hmle : (Slice.len t).val ≤ 100000 := ht_max
    omega
  obtain ⟨r, hr⟩ :=
    Dev.AppendCharTermination.loop1_terminates (Slice.len t) hmle j (0#i64)
      (by simp) (by
        have h0 : (0#i64 : Std.I64).val = 0 := Dev.AppendCharTermination.i64_zero_val
        have hjnn : (0 : ℤ) ≤ (j.val : ℤ) := Int.ofNat_nonneg _
        have hmcast : ((Slice.len t).val : ℤ) ≤ 100000 := by exact_mod_cast hmle
        show (0#i64 : Std.I64).val + (((Slice.len t).val : ℤ) - (j.val : ℤ)) < 2 ^ 63
        rw [h0]; omega)
  refine ⟨r, ?_⟩
  show (ok j >>= fun j => Aegis.AppendCharacters.append_characters_loop1 (Slice.len t) j 0#i64)
    = ok r
  rw [bind_tc_ok]
  exact hr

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
