import Aegis.IsDecomposable.Code.Funs

/-
Proof of `spec_8` (check-if-string-is-decomposable-into-value-equal-substrings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsDecomposable.Code.Spec8

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.IsDecomposable

/-- Generic loop-unfolding lemma: if the body returns `cont y`, the loop
    continues at `y`. -/
theorem loop_cont {α β : Type} (f : α → Std.Result (ControlFlow α β))
    (x y : α) (h : f x = ok (cont y)) : loop f x = loop f y := by
  have key : ∀ (g : ControlFlow α β → Std.Result β),
      ((ok (cont y) : Std.Result (ControlFlow α β)) >>= g) = g (cont y) :=
    fun g => by simp only [bind_tc_ok]
  conv_lhs => unfold loop
  rw [h]
  exact key _

/-- Generic loop-unfolding lemma: if the body returns `done v`, the loop
    terminates with `v`. -/
theorem loop_done {α β : Type} (f : α → Std.Result (ControlFlow α β))
    (x : α) (v : β) (h : f x = ok (done v)) : loop f x = ok v := by
  have key : ∀ (g : ControlFlow α β → Std.Result β),
      ((ok (done v) : Std.Result (ControlFlow α β)) >>= g) = g (done v) :=
    fun g => by simp only [bind_tc_ok]
  conv_lhs => unfold loop
  rw [h]
  exact key _

/-- Reading a slice index that is in bounds returns the byte. -/
theorem idx_eq (s : Slice Std.U8) (k : Std.Usize)
    (h : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'h) := by
  have key : (s.val[k.val]? : Option Std.U8) = some (s.val[k.val]'h) :=
    List.getElem?_eq_getElem h
  unfold Aeneas.Std.Slice.index_usize
  split
  · rename_i heq
    exfalso
    rw [show (s[k]? : Option Std.U8) = some (s.val[k.val]'h) from key] at heq
    exact absurd heq (by simp)
  · rename_i x heq
    rw [show (s[k]? : Option Std.U8) = some (s.val[k.val]'h) from key] at heq
    exact (Option.some.inj heq).symm ▸ rfl

/-- Any index bounded by the (≤ 1000) list length is below the architecture
    word size, hence a valid `Usize`. -/
theorem idx_lt_numBits (s : Slice Std.U8) (hlen' : s.val.length ≤ 1000) (m : ℕ)
    (hm : m ≤ s.val.length) :
    m < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ UScalarTy.Usize.numBits := by
    show 32 ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  calc m ≤ s.val.length := hm
    _ ≤ 1000 := hlen'
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Two `Usize`s with equal underlying natural-number values are equal. -/
theorem usize_val_injective {k j : Std.Usize} (h : k.val = j.val) : k = j := by
  cases k; cases j; simp_all [UScalar]
  exact BitVec.toNat_inj.mp h

/-- The successor operation on `Usize` (which wraps on overflow) behaves as
    ordinary addition when there is no overflow. -/
theorem uscalar_add_one (j : Std.Usize)
    (h : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ j' : Std.Usize, UScalar.add j (1#usize) = ok j' ∧ j'.val = j.val + 1 := by
  refine ⟨⟨j.val + 1, h⟩, ?_⟩
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.ofNatCore
  have hb : UScalar.check_bounds UScalarTy.Usize (j.val + (1#usize).val) = true := by
    show decide (j.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits) = true
    have : (1#usize : Std.Usize).val = 1 := rfl
    rw [this]; simpa using h
  simp only [hb, dif_pos, Result.ofOption]
  refine ⟨?_, rfl⟩
  congr 2

/-- Inner loop spec: starting the run-detection loop at index `j`, with `i` the
    run's base index (`i < n = len`), the loop returns an index `j1` such that
    `j ≤ j1 ≤ n`, all indices in `[j, j1)` satisfy `s.val[k]? = some s.val[i]`,
    and either `j1 = n` or the byte at `j1` differs from `s.val[i]`. -/
theorem inner_spec (s : Slice Std.U8) (n i j : Std.Usize)
    (hn : i.val < s.val.length) (hlen : n.val = s.val.length) (hlen' : s.val.length ≤ 1000)
    (hj : j.val ≤ n.val) :
    ∃ j1 : Std.Usize, is_decomposable_loop0_loop0 s n i j = ok j1 ∧ j.val ≤ j1.val ∧ j1.val ≤ n.val ∧
      (∀ k : Std.Usize, j.val ≤ k.val → k.val < j1.val →
        s.val[k.val]? = some (s.val[i.val])) ∧
      (j1.val = n.val ∨
        (j1.val < s.val.length ∧ s.val[j1.val]? ≠ some (s.val[i.val]))) := by
  -- strong induction on n - j
  generalize hm : n.val - j.val = m
  induction m using Nat.strong_induction_on generalizing j with
  | _ m ih =>
    by_cases hjn : j.val < n.val
    · -- j < n: evaluate one step
      have hbody : is_decomposable_loop0_loop0 s n i j
          = loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) j := rfl
      by_cases hbyte : s.val[j.val]'(by omega) = s.val[i.val]'hn
      · -- bytes equal: loop continues at the successor j'
        have hovl : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h32 : 32 ≤ UScalarTy.Usize.numBits := by
            show 32 ≤ System.Platform.numBits
            exact System.Platform.le_numBits
          have hle : j.val + 1 ≤ s.val.length := by omega
          calc j.val + 1 ≤ s.val.length := hle
            _ ≤ 1000 := hlen'
            _ < 2 ^ 32 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
        obtain ⟨j', hadd, hj'⟩ := uscalar_add_one j hovl
        have hjn' : j < n := hjn
        have hadd' : j + 1#usize = ok j' := hadd
        have hstep : is_decomposable_loop0_loop0.body s n i j
            = ok (cont j') := by
          conv_lhs => unfold is_decomposable_loop0_loop0.body
          rw [if_pos hjn']
          rw [idx_eq s j (by omega), idx_eq s i hn]
          simp only [bind_ok, if_pos hbyte, hadd', bind_ok]
        have hrec : is_decomposable_loop0_loop0 s n i j
            = loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) j' := by
          rw [hbody]
          exact loop_cont _ j j' hstep
        -- apply IH at j'
        have hlt : n.val - j'.val = m - 1 := by omega
        have hj1le : j'.val ≤ n.val := by omega
        obtain ⟨j1, hloop1, hge, hle, hrun, hterm⟩ :=
          ih (m - 1) (by omega) j' hj1le hlt
        refine ⟨j1, ?_, le_trans (show j.val ≤ j'.val by omega) hge, hle, ?_, hterm⟩
        · show is_decomposable_loop0_loop0 s n i j = ok j1
          rw [hrec]; exact hloop1
        · intro k hk1 hk2
          by_cases hkj : k.val = j.val
          · -- k = j: byte at j equals byte at i
            have keqj : k = j := usize_val_injective hkj
            rw [keqj]
            have hget : s.val[j.val]? = some (s.val[j.val]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            rw [hget, hbyte]
          · -- k ≥ j+1 = j'
            have hkge : j'.val ≤ k.val := by omega
            exact hrun k hkge hk2
      · -- bytes differ: loop terminates at j
        have hjn' : j < n := hjn
        have hstep : is_decomposable_loop0_loop0.body s n i j
            = ok (done j) := by
          conv_lhs => unfold is_decomposable_loop0_loop0.body
          rw [if_pos hjn']
          rw [idx_eq s j (by omega), idx_eq s i hn]
          simp only [bind_ok, if_neg hbyte]
        have hrec : is_decomposable_loop0_loop0 s n i j = ok j := by
          rw [hbody]
          exact loop_done _ j j hstep
        refine ⟨j, hrec, le_refl _, hj, ?_, ?_⟩
        · intro k hk1 hk2; omega
        · right
          refine ⟨by omega, ?_⟩
          intro hcontra
          apply hbyte
          have hget : s.val[j.val]? = some (s.val[j.val]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [hget] at hcontra
          exact Option.some.inj hcontra
    · -- j ≥ n, so j = n
      have hjeq : j.val = n.val := le_antisymm hj (by omega)
      have hbd : is_decomposable_loop0_loop0.body s n i j = ok (done j) := by
        conv_lhs => unfold is_decomposable_loop0_loop0.body
        rw [if_neg (by simp [hjeq])]
      refine ⟨j, ?_, le_refl _, hj, ?_, ?_⟩
      · exact loop_done _ j j hbd
      · intro k hk1 hk2; omega
      · left; exact hjeq

/-- Subtraction on `Usize` behaves like ordinary truncated subtraction when
    there is no underflow. -/
theorem uscalar_sub_eq (a b : Std.Usize) (h : ¬ a.val < b.val) :
    ∃ v : Std.Usize, a - b = ok v ∧ v.val = a.val - b.val := by
  refine ⟨⟨a.val - b.val, ?_⟩, ?_, rfl⟩
  · have hb : a.val < 2 ^ UScalarTy.Usize.numBits := a.bv.isLt
    omega
  · show UScalar.sub a b = _
    unfold UScalar.sub
    rw [if_neg (by simpa using h)]
    refine congrArg ok ?_
    simp only [BitVec.ofFin_eq_ofNat]

/-- Modulo by `3` on `Usize` behaves like ordinary natural-number modulo. -/
theorem uscalar_mod_three (x : Std.Usize) :
    ∃ v : Std.Usize, x % (3#usize) = ok v ∧ v.val = x.val % 3 := by
  refine ⟨⟨x.val % 3, ?_⟩, ?_, rfl⟩
  · have h32 : 32 ≤ UScalarTy.Usize.numBits := by
      show 32 ≤ System.Platform.numBits; exact System.Platform.le_numBits
    have hlt : x.val % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h5 : (5:ℕ) ≤ UScalarTy.Usize.numBits := le_trans (by norm_num) h32
    have h3 : (3:ℕ) ≤ 2 ^ 5 := by norm_num
    calc x.val % 3 < 3 := hlt
      _ ≤ 2 ^ 5 := h3
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h5
  · show x.rem (3#usize) = _
    unfold UScalar.rem
    rw [if_pos (by rfl)]
    refine congrArg ok ?_
    conv_rhs => rw [BitVec.ofFin_eq_ofNat]
    rw [BitVec.umod_eq, BitVec.umod_def]
    congr 1

/-- The outer loop body, when the index `i < n`, evaluates its state
    transition. Given the run-detection endpoint `j1` found by the inner loop,
    the new state is `(have_two', ok1', j1)` with `rem = (j1 - i) % 3`. -/
theorem outer_iter (s : Slice Std.U8) (n : Std.Usize) (have_two ok1 : Bool)
    (i : Std.Usize) (hn : i.val < s.val.length) (hlen : n.val = s.val.length)
    (hlen' : s.val.length ≤ 1000) :
    ∃ j1 : Std.Usize, i.val + 1 ≤ j1.val ∧ j1.val ≤ n.val ∧
      (∀ k : Std.Usize, i.val + 1 ≤ k.val → k.val < j1.val →
        s.val[k.val]? = some (s.val[i.val])) ∧
      (j1.val = n.val ∨
        (j1.val < s.val.length ∧ s.val[j1.val]? ≠ some (s.val[i.val]))) ∧
      is_decomposable_loop0.body s n have_two ok1 i =
        (if (j1.val - i.val) % 3 = 1 then ok (cont (have_two, false, j1))
         else if (j1.val - i.val) % 3 = 2 then
            (if have_two then ok (cont (have_two, false, j1)) else ok (cont (true, ok1, j1)))
         else ok (cont (have_two, ok1, j1))) := by
  have hovl : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 32 ≤ UScalarTy.Usize.numBits := by
      show 32 ≤ System.Platform.numBits
      exact System.Platform.le_numBits
    have hle : i.val + 1 ≤ s.val.length := by omega
    calc i.val + 1 ≤ s.val.length := hle
      _ ≤ 1000 := hlen'
      _ < 2 ^ 32 := by norm_num
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
  obtain ⟨jnext, hadd, hjnext⟩ := uscalar_add_one i hovl
  -- inner loop from `jnext` finds the run endpoint
  obtain ⟨j1, hloop, hj1ge, hj1le, hbytes, hterm⟩ :=
    inner_spec s n i jnext hn hlen hlen' (by omega)
  refine ⟨j1, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact hj1le
  · intro k hk1 hk2
    exact hbytes k (by omega) hk2
  · exact hterm
  · -- evaluate the body one step
    conv_lhs => unfold is_decomposable_loop0.body
    have hin : i < n := by
      have h1 : i.val < n.val := by rw [hlen]; exact hn
      exact h1
    rw [if_pos hin]
    rw [show i + 1#usize = UScalar.add i (1#usize) from rfl, hadd]
    simp only [bind_ok]
    rw [hloop]
    simp only [bind_ok]
    -- reduce `j1 - i`
    obtain ⟨rlen, hrlen, hrlenval⟩ := uscalar_sub_eq j1 i (by omega)
    rw [hrlen]
    simp only [bind_ok]
    -- reduce `rlen % 3`
    obtain ⟨rem, hrem, hremval⟩ := uscalar_mod_three rlen
    rw [hrem]
    simp only [bind_ok]
    -- now compare the two `cont` results
    have hval : (rlen.val) % 3 = (j1.val - i.val) % 3 := by rw [hrlenval]
    have hv1 : (1#usize : Std.Usize).val = 1 := rfl
    have hv2 : (2#usize : Std.Usize).val = 2 := rfl
    -- equivalence between the `rem`-conditions and the numeric conditions
    have hc1iff : (rem = (1#usize : Std.Usize)) ↔ ((j1.val - i.val) % 3 = 1) := by
      constructor
      · intro h; have := congrArg (fun x : Std.Usize => x.val) h
        rw [hremval, hval, hv1] at this; exact this
      · intro h; apply usize_val_injective; rw [hremval, hval, hv1]; exact h
    have hc2iff : (rem = (2#usize : Std.Usize)) ↔ ((j1.val - i.val) % 3 = 2) := by
      constructor
      · intro h; have := congrArg (fun x : Std.Usize => x.val) h
        rw [hremval, hval, hv2] at this; exact this
      · intro h; apply usize_val_injective; rw [hremval, hval, hv2]; exact h
    by_cases hc1 : (j1.val - i.val) % 3 = 1
    · rw [if_pos (hc1iff.mpr hc1), if_pos hc1]
    · rw [if_neg (fun h => hc1 (hc1iff.mp h)), if_neg hc1]
      by_cases hc2 : (j1.val - i.val) % 3 = 2
      · rw [if_pos (hc2iff.mpr hc2), if_pos hc2]
      · rw [if_neg (fun h => hc2 (hc2iff.mp h)), if_neg hc2]

/-- When the starting state has `ok1 = false`, the outer loop terminates with a
    pair whose second component is `false`. -/
theorem loop_false (s : Slice Std.U8) (n : Std.Usize) (hlen : n.val = s.val.length)
    (hlen' : s.val.length ≤ 1000) :
    ∀ (k : ℕ) (have_two ok1 : Bool) (i : Std.Usize),
      ok1 = false → n.val - i.val = k →
      ∃ h2 : Bool, is_decomposable_loop0 s n have_two ok1 i = ok (h2, false) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro have_two ok1 i ho hk
    by_cases hin : i.val < n.val
    · -- one step, then recurse
      have hin' : i.val < s.val.length := by rw [← hlen]; exact hin
      obtain ⟨j1, hj1lo, hj1hi, hbytes, hterm, hbody⟩ :=
        outer_iter s n have_two ok1 i hin' hlen hlen'
      -- the new ok1 is false in every remainder case
      have hnew : ∃ h2' : Bool,
          is_decomposable_loop0.body s n have_two ok1 i
            = ok (cont (h2', false, j1)) := by
        rw [hbody]
        by_cases hc1 : (j1.val - i.val) % 3 = 1
        · exact ⟨have_two, by rw [if_pos hc1]⟩
        · rw [if_neg hc1]
          by_cases hc2 : (j1.val - i.val) % 3 = 2
          · rw [if_pos hc2]
            by_cases ht : have_two = true
            · exact ⟨have_two, by rw [if_pos ht]⟩
            · exact ⟨true, by rw [if_neg ht, ho]⟩
          · rw [if_neg hc2]
            exact ⟨have_two, by rw [ho]⟩
      obtain ⟨h2', hb'⟩ := hnew
      -- recurse on the new state: measure decreases since j1.val > i.val
      have hmono : n.val - j1.val < k := by omega
      obtain ⟨h2'', hloop⟩ := ih (n.val - j1.val) hmono h2' false j1 rfl rfl
      refine ⟨h2'', ?_⟩
      have heq : is_decomposable_loop0 s n have_two ok1 i
          = loop (fun (p : Bool × Bool × Std.Usize) =>
              is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, ok1, i) := rfl
      have hcont : is_decomposable_loop0 s n have_two ok1 i
          = loop (fun (p : Bool × Bool × Std.Usize) =>
              is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (h2', false, j1) := by
        rw [heq]
        refine loop_cont _ _ _ ?_
        show is_decomposable_loop0.body s n have_two ok1 i = _
        exact hb'
      rw [hcont]
      exact hloop
    · -- i ≥ n: loop terminates with (have_two, ok1) = (have_two, false)
      refine ⟨have_two, ?_⟩
      subst ho
      have hbd : is_decomposable_loop0.body s n have_two false i = ok (done (have_two, false)) := by
        conv_lhs => unfold is_decomposable_loop0.body
        rw [if_neg (by simp [hin])]
      have heq : is_decomposable_loop0 s n have_two false i
          = loop (fun (p : Bool × Bool × Std.Usize) =>
              is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, false, i) := rfl
      rw [heq]
      exact loop_done (fun (p : Bool × Bool × Std.Usize) =>
          is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, false, i)
        (have_two, false) hbd

/-- The outer loop, starting at a run start `i` with `ok1 = true`, and with a
    target run start `l ≥ i`, terminates with second component `false`.  This is
    the key alignment lemma: the loop walks the maximal runs from `i` onwards,
    and whichever run has length `≡ 1 (mod 3)` forces `ok1 := false`. -/
theorem reaches_l (s : Slice Std.U8) (n : Std.Usize)
    (hlen : n.val = s.val.length) (hlen' : s.val.length ≤ 1000)
    (l u : ℕ) (hl_lt : l < s.val.length) (hl0 : 0 ≤ l) (hlu : l < u) (hun_le : u ≤ s.val.length)
    (hrunlb : ∀ (ha : 0 < l) (hb : l < s.val.length),
      s.val[l - 1]'(by omega) ≠ s.val[l]'hb)
    (hrunur : ∀ (hb : u < s.val.length), s.val[u]'hb ≠ s.val[u - 1]'(by omega))
    (hflat : ∀ (i : ℕ) (hi1 : l ≤ i) (hi2 : i < u) (hil : i < s.val.length),
      s.val[i]'hil = s.val[l]'(by omega))
    (hmod : (u - l) % 3 = 1) :
    ∀ (k : ℕ) (have_two ok1 : Bool) (i : Std.Usize),
      ok1 = true → i.val < n.val → (hi_lb : i.val - 1 < s.val.length) → (hi_ub : i.val < s.val.length) →
      (i.val = 0 ∨
        (0 < i.val → s.val[i.val - 1]'hi_lb ≠ s.val[i.val]'hi_ub)) →
        i.val ≤ l → n.val - i.val = k →
        ∃ h2 : Bool, is_decomposable_loop0 s n have_two ok1 i = ok (h2, false) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro have_two ok1 i hok1 hstart hi_lb hi_ub hdisj hile hk
    -- `i.val < n.val` because `i.val ≤ l < length = n.val`
    have hln : l < n.val := by rw [hlen]; exact hl_lt
    have hin : i.val < n.val := by omega
    have hbody := outer_iter s n have_two ok1 i (by rw [← hlen]; exact hin) hlen hlen'
    obtain ⟨j1, hj1lo, hj1hi, hbytes, hterm, hbodyeq⟩ := hbody
    -- The full loop unfolds to one step of the body.
    have heq : is_decomposable_loop0 s n have_two ok1 i
        = loop (fun (p : Bool × Bool × Std.Usize) =>
            is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, ok1, i) := rfl
    -- Case split on whether we have reached the target run start.
    rcases Nat.lt_or_ge i.val l with hstep | hbase
    · -- STEP case: i.val < l.val.  Show j1.val ≤ l, recurse.
      -- First, `j1.val ≤ l`: otherwise `l` sits inside the current run.
      have hj1le : j1.val ≤ l := by
        by_contra hlt
        push_neg at hlt  -- l < j1.val
        -- l ∈ [i+1, j1): so s[l] = s[i]
        have hlle : l ≤ s.val.length := le_of_lt hl_lt
        have hidxl : l < 2 ^ UScalarTy.Usize.numBits := idx_lt_numBits s hlen' l hlle
        have hlbnd : i.val + 1 ≤ l := by omega
        have hlbyte : s.val[l]? = some (s.val[i.val]) :=
          hbytes ⟨l, hidxl⟩ hlbnd hlt
        have hlget : s.val[l]'(by omega) = s.val[i.val] := by
          have := hlbyte
          rw [List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        -- but l is a run start, contradiction
        have hlpos : 0 < l := by omega
        have hne := hrunlb hlpos hl_lt
        -- s[l-1] = s[l] because l-1 ∈ [i, j1) ... need l-1 compared to i
        -- i.val < l.val so i.val ≤ l.val - 1
        rcases Nat.lt_or_ge i.val (l - 1) with hcase | hcase
        · -- l-1 ∈ [i+1, j1)
          have hidx1 : l - 1 < 2 ^ UScalarTy.Usize.numBits :=
            idx_lt_numBits s hlen' (l - 1) (by omega)
          have hi1 : i.val + 1 ≤ l - 1 := by omega
          have hi2 : l - 1 < j1.val := by omega
          have hl1len : l - 1 < s.val.length := by omega
          have : s.val[l - 1]'hl1len = s.val[i.val] := by
            have hb := hbytes ⟨l - 1, hidx1⟩ hi1 hi2
            have hget := List.getElem?_eq_getElem (l := s.val) hl1len
            have heq2 : (some (s.val[l - 1]'hl1len) : Option Std.U8) = some (s.val[i.val]) :=
              hget ▸ hb
            exact Option.some.inj heq2
          exact hne (this.trans hlget.symm)
        · -- l-1 = i.val: the byte at l-1 IS the byte at i (same index).
          have heqi : i.val = l - 1 := by omega
          have hidx : (l - 1) < s.val.length := by omega
          have hbyte : s.val[l - 1]'hidx = s.val[i.val] :=
            getElem_congr_idx (show l - 1 = i.val from by omega)
          exact hne (hbyte.trans hlget.symm)
      -- j1.val < length (since j1 ≤ l < length)
      have hj1lt : j1.val < s.val.length := by omega
      -- j1 is a run start
      have hj1start : j1.val = 0 ∨
          (0 < j1.val → s.val[j1.val - 1]'(by omega) ≠ s.val[j1.val]'(by omega)) := by
        right
        intro _
        -- s[j1-1] = s[i] (j1-1 ∈ [i+1,j1)), s[j1] ≠ s[i] from termination condition
        have hj1m1num : j1.val - 1 < 2 ^ UScalarTy.Usize.numBits :=
          idx_lt_numBits s hlen' (j1.val - 1) (by omega)
        have hj1m1len : j1.val - 1 < s.val.length := by omega
        have hpre : s.val[j1.val - 1]'hj1m1len = s.val[i.val] := by
          rcases Nat.lt_or_ge i.val (j1.val - 1) with hlt | hge
          · -- j1-1 ∈ [i+1, j1)
            have hlow : i.val + 1 ≤ j1.val - 1 := by omega
            have hjub : j1.val - 1 < j1.val := by omega
            have hb := hbytes ⟨j1.val - 1, hj1m1num⟩ hlow hjub
            have hget := List.getElem?_eq_getElem (l := s.val) hj1m1len
            have heq2 : (some (s.val[j1.val - 1]'hj1m1len) : Option Std.U8) = some (s.val[i.val]) :=
              hget ▸ hb
            exact Option.some.inj heq2
          · -- j1-1 = i
            have heqi : i.val = j1.val - 1 := by omega
            exact getElem_congr_idx (show j1.val - 1 = i.val from by omega)
        rcases hterm with hend | ⟨_, hne⟩
        · -- j1.val = n.val, but j1.val < length = n.val, contradiction
          omega
        · -- s[j1] ≠ s[i]
          intro hcontra
          apply hne
          rw [List.getElem?_eq_getElem (by omega)]
          -- s[j1]? = some s[j1], and s[j1] = s[i]
          have : s.val[j1.val] = s.val[i.val] := by
            rw [← hpre]; exact hcontra.symm
          rw [this]
      -- Now split on the remainder to know the new ok1.
      -- rem := (j1.val - i.val) % 3
      by_cases hc1 : (j1.val - i.val) % 3 = 1
      · -- rem = 1: ok1 becomes false, terminate via loop_false.
        rw [if_pos hc1] at hbodyeq
        -- body = ok (cont (have_two, false, j1))
        have hcont : is_decomposable_loop0 s n have_two ok1 i
            = loop (fun (p : Bool × Bool × Std.Usize) =>
                is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, false, j1) := by
          rw [heq]
          refine loop_cont _ _ _ ?_
          show is_decomposable_loop0.body s n have_two ok1 i = _
          exact hbodyeq
        obtain ⟨h2, hh⟩ := loop_false s n hlen hlen' (n.val - j1.val) have_two false j1 rfl rfl
        exact ⟨h2, by rw [hcont]; exact hh⟩
      · -- rem ≠ 1: new ok1 is `b`; if false use loop_false, else recurse.
        rw [if_neg hc1] at hbodyeq
        by_cases hc2 : (j1.val - i.val) % 3 = 2
        · rw [if_pos hc2] at hbodyeq
          -- new ok1 = if have_two then false else ok1
          by_cases ht : have_two = true
          · rw [if_pos ht] at hbodyeq
            -- ok1 becomes false
            have hcont : is_decomposable_loop0 s n have_two ok1 i
                = loop (fun (p : Bool × Bool × Std.Usize) =>
                    is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, false, j1) := by
              rw [heq]
              refine loop_cont _ _ _ ?_
              show is_decomposable_loop0.body s n have_two ok1 i = _
              exact hbodyeq
            rw [hcont]
            exact loop_false s n hlen hlen' (n.val - j1.val) have_two false j1 rfl rfl
          · rw [if_neg ht] at hbodyeq
            -- ok1 stays ok1 = true, have_two becomes true in this branch
            have hcont : is_decomposable_loop0 s n have_two ok1 i
                = loop (fun (p : Bool × Bool × Std.Usize) =>
                    is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (true, ok1, j1) := by
              rw [heq]
              refine loop_cont _ _ _ ?_
              show is_decomposable_loop0.body s n have_two ok1 i = _
              exact hbodyeq
            rw [hcont]
            exact ih (n.val - j1.val) (by omega) true ok1 j1 hok1 (by omega) (by omega) (by omega) hj1start (by omega) rfl
        · rw [if_neg hc2] at hbodyeq
          -- rem = 0: ok1 stays ok1 = true
          have hcont : is_decomposable_loop0 s n have_two ok1 i
              = loop (fun (p : Bool × Bool × Std.Usize) =>
                  is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, ok1, j1) := by
            rw [heq]
            refine loop_cont _ _ _ ?_
            show is_decomposable_loop0.body s n have_two ok1 i = _
            exact hbodyeq
          rw [hcont]
          exact ih (n.val - j1.val) (by omega) have_two ok1 j1 hok1 (by omega) (by omega) (by omega) hj1start (by omega) rfl
    · -- BASE case: i.val = l.val.  The current run IS [l,u), rem = 1.
      have hieq : i.val = l := le_antisymm hile hbase
      -- show j1.val = u using maximality of [l,u)
      have hj1eq : j1.val = u := by
        -- helper: for k with l ≤ k < u, s[k] = s[l]
        have hflat' : ∀ (k : ℕ) (hk1 : l ≤ k) (hk2 : k < u) (hkl : k < s.val.length),
            s.val[k]'hkl = s.val[l]'hl_lt := by
          intro k hk1 hk2 hkl
          exact hflat k hk1 hk2 hkl
        have husub : u ≥ l + 1 := Nat.succ_le_of_lt hlu
        apply le_antisymm
        · -- j1.val ≤ u
          by_contra hlt
          push_neg at hlt  -- u < j1.val
          -- u ∈ [i+1, j1) since i+1 = l+1 ≤ u
          have hu_mem : s.val[u]? = some (s.val[i.val]) :=
            hbytes ⟨u, idx_lt_numBits s hlen' u hun_le⟩
              (hieq ▸ Nat.succ_le_of_lt hlu) hlt
          have hu_eq : s.val[u]'(by omega) = s.val[i.val] := by
            rw [List.getElem?_eq_getElem (by omega)] at hu_mem
            exact Option.some.inj hu_mem
          -- right bdry at u
          rcases Nat.lt_or_ge u s.val.length with hun | hun
          · have hne := hrunur hun
            -- s[u-1] = s[l]
            have hpre : s.val[u - 1]'(by omega) = s.val[l]'hl_lt :=
              hflat' (u - 1) (by omega) (by omega) (by omega)
            -- but s[u] = s[i] = s[l] = s[u-1], contradicting hne
            apply hne
            have hil : s.val[i.val]'hi_ub = s.val[l]'hl_lt :=
              getElem_congr_idx hieq
            rw [hu_eq, hil, ← hpre]
          · -- u ≥ length, but u < j1 ≤ n = length, contradiction
            omega
        · -- u ≤ j1.val
          by_contra hlt
          push_neg at hlt  -- j1.val < u
          -- j1 ∈ [l+1, u): so s[j1] = s[l] = s[i]
          have hj_eq : s.val[j1.val]'(lt_of_lt_of_le hlt hun_le) = s.val[l]'hl_lt :=
            hflat' j1.val (by omega) (by omega) (lt_of_lt_of_le hlt hun_le)
          have hj_eqi : s.val[j1.val]'(by omega) = s.val[i.val] := by
            have hil : s.val[j1.val]'(lt_of_lt_of_le hlt hun_le) = s.val[l]'hl_lt := hj_eq
            have hli : s.val[i.val]'hi_ub = s.val[l]'hl_lt :=
              getElem_congr_idx hieq
            rw [hil, hli]
          -- j1 < u ≤ n so j1 ≠ n, hence hterm forces s[j1] ≠ s[i]
          rcases hterm with hend | ⟨_, hne⟩
          · -- j1.val = n.val contradicts j1.val < u ≤ n.val
            have huN : u ≤ n.val := le_trans hun_le (le_of_eq hlen.symm)
            have hltN : j1.val < n.val := lt_of_lt_of_le hlt huN
            rw [hend] at hltN
            exact lt_irrefl _ hltN
          · -- s[j1]? ≠ some s[i], contradiction with s[j1] = s[i]
            apply hne
            rw [List.getElem?_eq_getElem (by omega)]
            have : s.val[j1.val] = s.val[i.val] := hj_eqi
            rw [this]
      -- now rem = (j1 - i) % 3 = (u - l) % 3 = 1
      have hrem1 : (j1.val - i.val) % 3 = 1 := by
        rw [hj1eq, hieq]; exact hmod
      rw [if_pos hrem1] at hbodyeq
      -- body = ok (cont (have_two, false, j1))
      have hcont : is_decomposable_loop0 s n have_two ok1 i
          = loop (fun (p : Bool × Bool × Std.Usize) =>
              is_decomposable_loop0.body s n p.1 p.2.1 p.2.2) (have_two, false, j1) := by
        rw [heq]
        refine loop_cont _ _ _ ?_
        show is_decomposable_loop0.body s n have_two ok1 i = _
        exact hbodyeq
      rw [hcont]
      exact loop_false s n hlen hlen' (n.val - j1.val) have_two false j1 rfl rfl

end Aegis.IsDecomposable

end -- Aegis.IsDecomposable.Code.Spec8

/-!
# Specifications of `Aegis.IsDecomposable.is_decomposable`

LeetCode problem `check-if-string-is-decomposable-into-value-equal-substrings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsDecomposable

  def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

  def runScan (cur : Option (Std.U8 × ℕ)) (acc : List ℕ) : List Std.U8 → List ℕ
    | [] =>
        match cur with
        | some (_, k) => acc ++ [k]
        | none => acc
    | b :: rest =>
        match cur with
        | some (c, k) =>
            if b = c then runScan (some (c, k + 1)) acc rest
            else runScan (some (b, 1)) (acc ++ [k]) rest
        | none => runScan (some (b, 1)) acc rest

  def RunLens (l : List Std.U8) : List ℕ := runScan none [] l

  def FlatOn (l : List Std.U8) (a b : ℕ) : Prop :=
    ∀ (hb : b ≤ l.length) (i : ℕ) (hi : a ≤ i) (hi' : i < b)
      (j : ℕ) (hj : a ≤ j) (hj' : j < b),
      l[i]'(by omega) = l[j]'(by omega)

  def IsMaximalRun (l : List Std.U8) (a b : ℕ) : Prop :=
    a < b ∧ b ≤ l.length ∧ FlatOn l a b ∧
      (∀ (ha : 0 < a) (hb : a < l.length), l[a - 1]'(by omega) ≠ l[a]'hb) ∧
      (∀ (hb : b < l.length), l[b]'hb ≠ l[b - 1]'(by omega))

  def AllEqual (l : List Std.U8) : Prop :=
    ∀ (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < l.length), l[i]'hi = l[j]'hj

  def BlockLens (bs : List ℕ) : List ℕ := (bs.zip (bs.drop 1)).map (fun p => p.2 - p.1)

  /-- Whenever the function returns a result r, r = true if and only if the following holds. Let L_0, L_1, ..., L_{m-1} be the lengths, in order, of all maximal runs of s, where a run is a nonempty interval [l,u) of indices with s[l] = s[l+1] = ... = s[u-1], with l = 0 or s[l-1] != s[l], and with u = len(s) or s[u] != s[u-1]. Then exactly one of the numbers L_0, ..., L_{m-1} is congruent to 2 modulo 3, and every other number among them is congruent to 0 modulo 3.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_1 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
            ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
              ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0)) := by
    sorry

  /-- For every s satisfying the preconditions, the function returns a result r (it does not fail).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_2 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∃ r : Bool, Aegis.IsDecomposable.is_decomposable s = ok r) := by
    sorry

  /-- Whenever the function returns a result r and r = true, len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_3 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        s.val.length % 3 = 2 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          s.val.length % 3 = 2) := by
    sorry

  /-- Whenever the function returns a result r and r = true, there exists an integer a with 0 <= a such that 3*a + 1 < len(s) and s[3*a] = s[3*a+1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_4 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
        ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
          s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r → r = true →
          ∃ (a : ℕ) (ha : 3 * a + 1 < s.val.length),
            s.val[3 * a]'(by omega) = s.val[3 * a + 1]'ha) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 2, r = true if and only if s[0] = s[1].
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_5 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen2 : s.val.length = 2) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen2 : s.val.length = 2), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val[0]'(by omega) = s.val[1]'(by omega))) := by
    sorry

  /-- Whenever the function returns a result r and len(s) = 5, r = true if and only if either (s[0] = s[1] and s[2] = s[3] and s[3] = s[4]) or (s[0] = s[1] and s[1] = s[2] and s[3] = s[4]).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_6 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen5 : s.val.length = 5) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔
          (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[2]'(by omega) = s.val[3]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
              s.val[1]'(by omega) = s.val[2]'(by omega) ∧
              s.val[3]'(by omega) = s.val[4]'(by omega))) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen5 : s.val.length = 5), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔
            (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[2]'(by omega) = s.val[3]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)) ∨
              (s.val[0]'(by omega) = s.val[1]'(by omega) ∧
                s.val[1]'(by omega) = s.val[2]'(by omega) ∧
                s.val[3]'(by omega) = s.val[4]'(by omega)))) := by
    sorry

  /-- If all bytes of s are equal, then whenever the function returns a result r, r = true if and only if len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (heq : AllEqual s.val) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val.length % 3 = 2) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (heq : AllEqual s.val), ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
          (r = true ↔ s.val.length % 3 = 2)) := by
    sorry

  /-- If s has a maximal interval [l,u) with 0 <= l < u <= len(s) such that s[l] = s[l+1] = ... = s[u-1], and no byte immediately before l (if any) equals s[l], and no byte immediately after u-1 (if any) equals s[u-1], and L = u - l satisfies L mod 3 = 1, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_8 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    obtain ⟨hlu, hun_le, hflaton, hlb, hur⟩ := hrun
    have hl_lt : l < s.val.length := lt_of_lt_of_le hlu hun_le
    -- flatness toward the base byte `s[l]`
    have hflat : ∀ (i : ℕ) (hi1 : l ≤ i) (hi2 : i < u) (hil : i < s.val.length),
        s.val[i]'hil = s.val[l]'(by omega) := by
      intro i hi1 hi2 hil
      exact hflaton hun_le i hi1 hi2 l (le_refl l) hlu
    -- the key alignment lemma, starting at index `0`
    have hzero_lt : (0#usize : Std.Usize).val < (Slice.len s).val := by
      have heq : (Slice.len s).val = s.val.length := rfl
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [heq, h0]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hlen
    have hkey :
        ∃ h2 : Bool,
          Aegis.IsDecomposable.is_decomposable_loop0 s (Slice.len s) false true 0#usize
            = ok (h2, false) :=
      Aegis.IsDecomposable.reaches_l s (Slice.len s) rfl hlen' l u hl_lt (Nat.zero_le l)
        hlu hun_le hlb hur hflat hmod
        ((Slice.len s).val - (0#usize).val) false true 0#usize rfl hzero_lt
        (by show (0#usize : Std.Usize).val - 1 < s.val.length; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hlen)
        (by show (0#usize : Std.Usize).val < s.val.length; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hlen)
        (by left; rfl) (by exact Nat.zero_le l) rfl
    obtain ⟨h2, hloop⟩ := hkey
    intro res hres
    -- unfold `is_decomposable` on the hypothesis
    have hdec : Aegis.IsDecomposable.is_decomposable s = ok false := by
      have hbind : (Aegis.IsDecomposable.is_decomposable_loop0 s (Slice.len s) false true 0#usize
          >>= fun p => if p.2 then ok p.1 else ok false) = ok false := by
        rw [hloop]; simp
      exact hbind
    rw [hdec] at hres
    unfold Aeneas.Std.Result at hres
    exact (Data.Coinductive.ret_inj (E := Bool) (α := RustEffect)).mp hres.symm

  theorem spec_8_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u : ℕ) (hrun : IsMaximalRun s.val l u) (hmod : (u - l) % 3 = 1), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- If s has two distinct maximal intervals [l,u) and [l',u') of the same type (all bytes inside each interval are equal and neither interval can be extended), whose lengths L = u - l and L' = u' - l' both satisfy L mod 3 = 2 and L' mod 3 = 2, then whenever the function returns a result res, res = false.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_9 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
      (hne : (l, u) ≠ (l', u'))
      (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (l u l' u' : ℕ) (hrun : IsMaximalRun s.val l u) (hrun' : IsMaximalRun s.val l' u')
        (hne : (l, u) ≠ (l', u'))
        (hmod : (u - l) % 3 = 2) (hmod' : (u' - l') % 3 = 2), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = false) := by
    sorry

  /-- Whenever the function returns a result res and res = true, there exist an integer k >= 1 and indices 0 = b_0 < b_1 < ... < b_k = len(s) such that for every t with 0 <= t < k, all bytes s[b_t], s[b_t+1], ..., s[b_{t+1}-1] are equal, the length b_{t+1}-b_t is either 2 or 3, and exactly one t has b_{t+1}-b_t = 2 (all other t have b_{t+1}-b_t = 3).
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_10 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)) :
      ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
        ∃ bs : List ℕ,
          2 ≤ bs.length ∧
            bs.head? = some 0 ∧
            bs.getLast? = some s.val.length ∧
            bs.Pairwise (· < ·) ∧
            (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
            (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
            (BlockLens bs).countP (fun L => L == 2) = 1 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi)), ∀ (res : Bool), Aegis.IsDecomposable.is_decomposable s = ok res → res = true →
          ∃ bs : List ℕ,
            2 ≤ bs.length ∧
              bs.head? = some 0 ∧
              bs.getLast? = some s.val.length ∧
              bs.Pairwise (· < ·) ∧
              (∀ p ∈ bs.zip (bs.drop 1), FlatOn s.val p.1 p.2) ∧
              (∀ L ∈ BlockLens bs, L = 2 ∨ L = 3) ∧
              (BlockLens bs).countP (fun L => L == 2) = 1) := by
    sorry

  /-- If for every i with 0 <= i < len(s) - 1, s[i] = s[i+1] if and only if t[i] = t[i+1], then whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, 1 <= len(t) <= 1000, len(s) = len(t), and every byte of s and of t is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_11 (s t : Slice Std.U8)
      (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
      (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
      (hlen : s.val.length = t.val.length)
      (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
      (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
        (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
          t.val[i]'(by omega) = t.val[i + 1]'(by omega))) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hs : 1 ≤ s.val.length) (hs' : s.val.length ≤ 1000)
        (ht : 1 ≤ t.val.length) (ht' : t.val.length ≤ 1000)
        (hlen : s.val.length = t.val.length)
        (hdigs : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hdigt : ∀ (i : ℕ) (hi : i < t.val.length), IsDigit (t.val[i]'hi))
        (hadj : ∀ (i : ℕ) (hi : i + 1 < s.val.length),
          (s.val[i]'(by omega) = s.val[i + 1]'hi ↔
            t.val[i]'(by omega) = t.val[i + 1]'(by omega))), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  /-- Whenever is_decomposable(s) returns res_s and is_decomposable(t) returns res_t, res_s = res_t.
    Preconditions: 1 <= len(s) <= 1000, every byte of s is an ASCII digit, and t is the byte sequence of length len(s) with t[i] = s[len(s)-1-i] for every 0 <= i < len(s). -/
  theorem spec_12 (s t : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (hlen_t : t.val.length = s.val.length)
      (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
        t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)) :
      ∀ (res_s res_t : Bool),
        Aegis.IsDecomposable.is_decomposable s = ok res_s →
          Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s t : Slice Std.U8)
        (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
        (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
        (hlen_t : t.val.length = s.val.length)
        (htrev : ∀ (i : ℕ) (hi : i < t.val.length),
          t.val[i]'hi = s.val[s.val.length - 1 - i]'(by omega)), ∀ (res_s res_t : Bool),
          Aegis.IsDecomposable.is_decomposable s = ok res_s →
            Aegis.IsDecomposable.is_decomposable t = ok res_t → res_s = res_t) := by
    sorry

  end AegisSpec.IsDecomposable
