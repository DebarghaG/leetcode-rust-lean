import Aegis.Search.Code.Funs

/-
Proof of `spec_1` (binary-search).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Search.Code.Correctness

/-!
# Correctness of the binary search

We prove that `Aegis.Search.search` finds the unique index of `target` in a
strictly-sorted slice, or `-1` when the target is absent.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.Search.Correctness

theorem hcast_val_of_lt (m : Std.Usize) (h63 : m.val < 2 ^ 63) :
    (UScalar.hcast Std.IScalarTy.I64 m).val = (m.val : ℤ) := by
  simp only [UScalar.hcast, BitVec.zeroExtend_eq_setWidth]
  unfold Aeneas.Std.IScalar.val
  rw [BitVec.toInt_setWidth]
  have hv : m.bv.toNat = m.val := rfl
  have hbits : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [hv, hbits]
  have hlt : (↑↑m : ℤ) < ((2 ^ 63 : ℕ) : ℤ) := by exact_mod_cast h63
  have hm64 : (↑↑m : ℤ) < ((2 ^ 64 : ℕ) : ℤ) := by
    have : (2 ^ 63 : ℕ) ≤ 2 ^ 64 := by norm_num
    exact_mod_cast lt_of_lt_of_le h63 (by exact_mod_cast this)
  have he : (↑↑m : ℤ) % ((2 ^ 64 : ℕ) : ℤ) = ↑↑m :=
    Int.emod_eq_of_lt (by positivity) hm64
  have hcond : (↑↑m : ℤ) % ((2 ^ 64 : ℕ) : ℤ) < (((2 ^ 64 : ℕ) : ℤ) + 1) / 2 := by
    rw [he]; omega
  rw [Int.bmod_eq_emod_of_lt (m := 2 ^ 64) hcond, he]

/-- Lifting a pure value yields a pure result. -/
theorem lift_eq {S : Type} (a : S) : Aeneas.Std.lift (a : S) = ok a :=
  «match».isOk.mp rfl

/-- Binding a pure value reduces to applying the continuation. -/
theorem bind_ret {R S : Type} (v : R)
    (f : R → Data.Coinductive.ITree RustEffect S) :
    Data.Coinductive.ITree.bind (Data.Coinductive.ITree.ret v) f = f v := by
  conv_lhs => unfold Data.Coinductive.ITree.bind
  rfl

/-- Binding a pure `ok` value reduces to applying the continuation. -/
theorem bind_ok {R S : Type} (v : R)
    (f : R → Result S) :
    Aeneas.Std.bind (ok v) f = f v := by
  exact Std.pure_bind v f

/-- Element accessed via `Slice.index_usize` at an in-bounds index. -/
theorem index_usize_eq (nums : Slice Std.I64) (mid : Std.Usize)
    (h : mid.val < nums.val.length) :
    Aeneas.Std.Slice.index_usize nums mid =
      ok (nums.val.get ⟨mid.val, h⟩) := by
  unfold Aeneas.Std.Slice.index_usize
  have hm : (nums[mid]? : Option Std.I64) = some (nums.val.get ⟨mid.val, h⟩) := by
    show (nums.val[mid.val]? : Option Std.I64) = some (nums.val.get ⟨mid.val, h⟩)
    exact List.getElem?_eq_getElem h
  rw [hm]

/-- Two is at most the maximal value of a `UScalar`. -/
theorem two_le_cMax : (2 : ℕ) ≤ UScalar.cMax Std.UScalarTy.Usize := by
  show (2:ℕ) ≤ Aeneas.Std.UScalar.rMax Std.UScalarTy.U32
  unfold Aeneas.Std.UScalar.rMax Aeneas.Std.U32.rMax
  norm_num

/-- Subtraction of in-range uscalars reduces to a pure result. -/
theorem sub_eq_ok (lo hi : Std.Usize) (hlt : lo < hi) :
    ∃ m : Std.UScalar Std.UScalarTy.Usize,
      (hi - lo : Result (Std.UScalar Std.UScalarTy.Usize)) = ok m ∧ m.val = hi.val - lo.val := by
  refine ⟨⟨hi.val - lo.val, by have := UScalar.hmax hi; have := UScalar.hmax lo; omega⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.sub hi lo = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (not_lt.mpr (le_of_lt hlt) : ¬ (hi.val < lo.val))]
  congr 1
  congr 1
  exact BitVec.ofFin_eq_ofNat.symm

/-- Division of a uscalar by `2` reduces to a pure result. -/
theorem div_eq_ok (x : Std.Usize) :
    ∃ m : Std.UScalar Std.UScalarTy.Usize,
      (x / Std.Usize.ofNat 2 two_le_cMax : Result (Std.UScalar Std.UScalarTy.Usize)) = ok m
        ∧ m.val = x.val / 2 := by
  refine ⟨⟨x.val / 2, by have := UScalar.hmax x; omega⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.div x _ = _
  unfold Aeneas.Std.UScalar.div
  have h2 : ((Std.Usize.ofNat 2 two_le_cMax).bv != 0) = true := by decide
  rw [if_pos h2]
  congr 1

/-- Addition of two uscalars reduces to a pure result (when the sum stays in range). -/
theorem add_eq_ok (a b : Std.Usize)
    (h : a.val + b.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    ∃ m : Std.UScalar Std.UScalarTy.Usize,
      (a + b : Result (Std.UScalar Std.UScalarTy.Usize)) = ok m ∧ m.val = a.val + b.val := by
  refine ⟨⟨a.val + b.val, h⟩, ?_, rfl⟩
  show Aeneas.Std.UScalar.add a b = _
  unfold Aeneas.Std.UScalar.add
  show Aeneas.Std.UScalar.tryMk Std.UScalarTy.Usize (a.val + b.val) = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by unfold Aeneas.Std.UScalar.check_bounds; simpa using h)]
  show (Result.ok (Aeneas.Std.UScalar.ofNatCore (a.val + b.val) _) : Result _) = _
  congr 1

/-- One unfolding step of the search loop. -/
theorem search_loop_step (nums : Slice Std.I64) (target : Std.I64) (lo hi : Std.Usize) :
    Aegis.Search.search_loop nums target lo hi =
      (do
        let r ← Aegis.Search.search_loop.body nums target lo hi
        match r with
          | ControlFlow.cont x => Aegis.Search.search_loop nums target x.1 x.2
          | ControlFlow.done x => ok x) := by
  show Aeneas.Std.loop (fun (p : Std.Usize × Std.Usize) =>
        Aegis.Search.search_loop.body nums target p.1 p.2) (lo, hi) = _
  conv_lhs => unfold Aeneas.Std.loop
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The loop body, reduced when `lo < hi`. -/
theorem body_eq_lt (nums : Slice Std.I64) (target : Std.I64) (lo hi : Std.Usize)
    (hlt : lo < hi) :
    ∃ mid : Std.Usize, lo ≤ mid ∧ mid < hi ∧
      Aegis.Search.search_loop.body nums target lo hi =
        Aeneas.Std.bind (nums.index_usize mid) (fun i2 =>
          if i2 = target then
            Aeneas.Std.bind (Aeneas.Std.lift (UScalar.hcast Std.IScalarTy.I64 mid))
              (fun i3 => ok (ControlFlow.done i3))
          else if i2 < target then
            Aeneas.Std.bind (mid + Std.Usize.ofNat 1 (by have := two_le_cMax; omega))
              (fun lo1 => ok (ControlFlow.cont (lo1, hi)))
          else ok (ControlFlow.cont (lo, mid))) := by
  -- the midpoint
  have hbound : lo.val + (hi.val - lo.val) / 2 < 2 ^ Std.UScalarTy.Usize.numBits := by
    have := UScalar.hmax hi; have := UScalar.hmax lo; omega
  set mid : Std.Usize := ⟨lo.val + (hi.val - lo.val) / 2, hbound⟩ with hmid
  have hmidval : mid.val = lo.val + (hi.val - lo.val) / 2 := rfl
  refine ⟨mid, ?_, ?_, ?_⟩
  · have := UScalar.hmax hi; have := UScalar.hmax lo; have := (UScalar.lt_equiv lo hi).mp hlt
    have hle : lo ≤ mid ↔ lo.val ≤ mid.val := UScalar.le_equiv lo mid
    rw [hle]; omega
  · have := UScalar.hmax hi; have := UScalar.hmax lo; have := (UScalar.lt_equiv lo hi).mp hlt
    have hlt2 : mid < hi ↔ mid.val < hi.val := UScalar.lt_equiv mid hi
    rw [hlt2]; omega
  · unfold Aegis.Search.search_loop.body
    rw [if_pos hlt]
    obtain ⟨m0, hm0, hm0v⟩ := sub_eq_ok lo hi hlt
    rw [hm0]
    -- bind (ok m0) g = g m0
    show Aeneas.Std.bind (ok m0) _ = _
    rw [bind_ok]
    -- now bind (m0/2) g2
    obtain ⟨m1, hm1, hm1v⟩ := div_eq_ok m0
    rw [hm1]
    show Aeneas.Std.bind (ok m1) _ = _
    rw [bind_ok]
    -- now bind (lo + m1) g3
    obtain ⟨m2, hm2, hm2v⟩ := add_eq_ok lo m1 (by
      have := UScalar.hmax lo; have := UScalar.hmax m1; omega)
    rw [hm2]
    show Aeneas.Std.bind (ok m2) _ = _
    rw [bind_ok]
    -- now the mid is lo + m2 ; the rest is comparisons
    have hm2val : m2.val = lo.val + (hi.val - lo.val) / 2 := by
      rw [hm2v, hm1v, hm0v]
    have hmid_eq : m2 = mid := by
      apply UScalar.val_eq_imp_iff.mpr
      rw [hm2val, hmidval]
    rw [hmid_eq]

/-- The loop body, reduced when `hi ≤ lo` (terminated), yields the value `-1`. -/
theorem body_eq_ge (nums : Slice Std.I64) (target : Std.I64) (lo hi : Std.Usize)
    (hle : hi ≤ lo) :
    ∃ w : Std.I64, Aegis.Search.search_loop.body nums target lo hi
        = ok (ControlFlow.done w) ∧ w.val = -1 := by
  unfold Aegis.Search.search_loop.body
  rw [if_neg (not_lt.mpr hle)]
  exact ⟨_, rfl, rfl⟩

/-- Main correctness of the search loop, by strong induction on the interval
    length. -/
theorem search_loop_exists (nums : Slice Std.I64) (target : Std.I64)
    (hmono : ∀ (i j : ℕ) (hi : i < nums.val.length) (hj : j < nums.val.length),
      i < j → (nums.val.get ⟨i, hi⟩ : Std.I64).val < (nums.val.get ⟨j, hj⟩ : Std.I64).val)
    (hlen : nums.val.length < 2 ^ 63) :
    ∀ (n : ℕ) (lo hi : Std.Usize), lo.val ≤ hi.val →
      (hi.val - lo.val : ℕ) ≤ n → lo.val < nums.val.length → hi.val ≤ nums.val.length →
      ∃ r : Std.I64, Aegis.Search.search_loop nums target lo hi = ok r ∧
        (((lo.val : ℤ) ≤ r.val ∧ r.val < (hi.val : ℤ) ∧
            ∀ h : r.val.toNat < nums.val.length,
              (nums.val.get ⟨r.val.toNat, h⟩) = target) ∨ r.val = -1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hle hn hlo hhi
    rcases lt_or_ge lo hi with hlt | hge
    · -- interval nonempty: reduce the body
      obtain ⟨mid, hmlo, hmhi, hbody⟩ := body_eq_lt nums target lo hi hlt
      have hmidhi : mid.val < hi.val := (UScalar.lt_equiv mid hi).mp hmhi
      have hmidlo : lo.val ≤ mid.val := (UScalar.le_equiv lo mid).mp hmlo
      have hmidlen : mid.val < nums.val.length := lt_of_lt_of_le hmidhi hhi
      -- the element at the midpoint
      set elt : Std.I64 := nums.val.get ⟨mid.val, hmidlen⟩ with helt
      -- reduce one search step
      rw [search_loop_step, hbody]
      -- bind over index_usize mid, then reduce inner binds
      have hidx : Aeneas.Std.Slice.index_usize nums mid = ok elt :=
        index_usize_eq nums mid hmidlen
      rw [hidx, bind_ok]
      -- midpoint successor, computed in the Result monad like the body does
      obtain ⟨mid1, hmid1_ok, hmid1val⟩ :=
        add_eq_ok mid (Std.Usize.ofNat 1 (by have := two_le_cMax; omega))
          (by
            have := UScalar.hmax hi; have := UScalar.hmax mid
            have h1 : (Std.Usize.ofNat 1 (by have := two_le_cMax; omega)).val = 1 := rfl
            omega)
      by_cases heq : elt = target
      · -- found: result is ok (hcast mid)
        rw [if_pos heq]
        simp only [lift_eq, bind_ok]
        have h63 : mid.val < 2 ^ 63 := by omega
        have hcastval : (UScalar.hcast Std.IScalarTy.I64 mid).val = (mid.val : ℤ) :=
          hcast_val_of_lt mid h63
        refine ⟨UScalar.hcast Std.IScalarTy.I64 mid, rfl, Or.inl ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [hcastval]; exact_mod_cast hmidlo
          · rw [hcastval]; exact_mod_cast hmidhi
          · intro h
            have htoNat : (UScalar.hcast Std.IScalarTy.I64 mid).val.toNat = mid.val := by
              rw [hcastval]; omega
            have hfin : (⟨(UScalar.hcast Std.IScalarTy.I64 mid).val.toNat, h⟩ :
                Fin nums.val.length) = ⟨mid.val, hmidlen⟩ := by
              apply Fin.ext; exact htoNat
            rw [hfin]; exact helt.trans heq
      · by_cases hlt : elt < target
        · -- recurse into the right sub-interval (mid+1, hi)
          rw [if_neg heq, if_pos hlt]
          -- reduce the midpoint successor computation
          rw [show (mid + Std.Usize.ofNat 1 (by have := two_le_cMax; omega))
              = ok mid1 from hmid1_ok]
          simp only [bind_ok]
          -- apply induction hypothesis on the right sub-interval
          have hsize : (hi.val - (mid.val + 1)) < n := by
            have := UScalar.hmax hi; have := UScalar.hmax lo; omega
          have h1val : (Std.Usize.ofNat 1 (by have := two_le_cMax; omega)).val = 1 := rfl
          have hb1 : mid1.val ≤ hi.val := by rw [hmid1val, h1val]; omega
          have hnR : hi.val - mid1.val ≤ hi.val - (mid.val + 1) := by
            rw [hmid1val, h1val]
          rcases lt_or_ge mid1.val (nums.val.length) with hmid1lt | hmid1ge
          · obtain ⟨r, hr_eq, hr_prop⟩ :=
              ih (hi.val - (mid.val + 1)) hsize mid1 hi
                hb1 hnR hmid1lt hhi
            rcases hr_prop with ⟨h1, h2, h3⟩ | h
            · refine ⟨r, hr_eq, Or.inl ⟨?_, h2, h3⟩⟩
              have hmr : (mid1.val : ℤ) ≤ r.val := h1
              have hml : (mid.val : ℤ) < (mid1.val : ℤ) := by rw [hmid1val]; omega
              have hlo' : (lo.val : ℤ) ≤ mid.val := by exact_mod_cast hmidlo
              omega
            · exact ⟨r, hr_eq, Or.inr h⟩
          · -- empty right interval: search returns -1
            have hempty : hi.val ≤ mid1.val := le_trans hhi hmid1ge
            obtain ⟨w, hwbody, hwval⟩ :=
              body_eq_ge nums target mid1 hi hempty
            refine ⟨w, ?_, Or.inr ?_⟩
            · rw [search_loop_step, hwbody]
              show Aeneas.Std.bind (ok (ControlFlow.done w)) _ = _
              rw [bind_ok]
            · exact hwval
        · -- recurse into the left sub-interval (lo, mid)
          rw [if_neg heq, if_neg hlt]
          simp only [bind_ok]
          -- apply induction hypothesis on the left sub-interval
          have hsize : (mid.val - lo.val) < n := by
            have := UScalar.hmax hi; have := UScalar.hmax lo; omega
          obtain ⟨r, hr_eq, hr_prop⟩ :=
            ih (mid.val - lo.val) hsize lo mid
              hmidlo (by omega) hlo (by omega)
          rcases hr_prop with ⟨h1, h2, h3⟩ | h
          · refine ⟨r, hr_eq, Or.inl ⟨h1, ?_, h3⟩⟩
            have hmh : (mid.val : ℤ) < (hi.val : ℤ) := by exact_mod_cast hmidhi
            have hrm : (r.val : ℤ) < (mid.val : ℤ) := h2
            omega
          · exact ⟨r, hr_eq, Or.inr h⟩
    · -- lo = hi: loop terminates immediately with -1
      have hgeval : hi.val ≤ lo.val := (UScalar.le_equiv hi lo).mp hge
      have hlohi : lo = hi := by
        apply UScalar.val_eq_imp_iff.mpr
        omega
      -- loop terminates: search_loop = ok w for some w with w.val = -1
      obtain ⟨w, hwbody, hwval⟩ := body_eq_ge nums target lo hi (le_of_eq hlohi.symm)
      refine ⟨w, ?_, Or.inr ?_⟩
      · rw [search_loop_step, hwbody]
        show Aeneas.Std.bind (ok (ControlFlow.done w)) _ = _
        rw [bind_ok]
      · exact hwval

/-- Adjacent strict monotonicity implies full strict monotonicity. -/
theorem mono_of_adjacent (nums : Slice Std.I64)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < nums.val.length),
      (nums.val.get ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ : Std.I64).val <
        (nums.val.get ⟨i + 1, hi⟩ : Std.I64).val) :
    ∀ (i j : ℕ) (hi : i < nums.val.length) (hj : j < nums.val.length),
      i < j → (nums.val.get ⟨i, hi⟩ : Std.I64).val < (nums.val.get ⟨j, hj⟩ : Std.I64).val := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
    · -- i < k
      have hik : i < k := hlt
      have hk : k < nums.val.length := Nat.lt_of_succ_lt hj
      have h1 := ih hk hik
      have h2 := hadj k hj
      show (nums.val.get ⟨i, hi⟩ : Std.I64).val < (nums.val.get ⟨k + 1, hj⟩ : Std.I64).val
      exact lt_of_lt_of_le h1 (le_of_lt h2)
    · -- i = k
      subst heq
      exact hadj i hj

/-- If the target occurs in the interval `[lo, hi)`, the search loop finds it
    (returns the left, "found" branch). -/
theorem search_loop_found (nums : Slice Std.I64) (target : Std.I64)
    (hmono : ∀ (i j : ℕ) (hi : i < nums.val.length) (hj : j < nums.val.length),
      i < j → (nums.val.get ⟨i, hi⟩ : Std.I64).val < (nums.val.get ⟨j, hj⟩ : Std.I64).val)
    (hlen : nums.val.length < 2 ^ 63) :
    ∀ (n : ℕ) (lo hi : Std.Usize), lo.val ≤ hi.val →
      (hi.val - lo.val : ℕ) ≤ n → lo.val < nums.val.length → hi.val ≤ nums.val.length →
      (∃ (i : ℕ) (hih : i < nums.val.length), lo.val ≤ i ∧ i < hi.val ∧
          (nums.val.get ⟨i, hih⟩ : Std.I64).val = target.val) →
      ∃ r : Std.I64, Aegis.Search.search_loop nums target lo hi = ok r ∧
        ((lo.val : ℤ) ≤ r.val ∧ r.val < (hi.val : ℤ) ∧
            ∀ h : r.val.toNat < nums.val.length,
              (nums.val.get ⟨r.val.toNat, h⟩) = target) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hle hn hlo hhi hocc
    rcases lt_or_ge lo hi with hlt | hge
    · -- interval nonempty: reduce the body
      obtain ⟨mid, hmlo, hmhi, hbody⟩ := body_eq_lt nums target lo hi hlt
      have hmidhi : mid.val < hi.val := (UScalar.lt_equiv mid hi).mp hmhi
      have hmidlo : lo.val ≤ mid.val := (UScalar.le_equiv lo mid).mp hmlo
      have hmidlen : mid.val < nums.val.length := lt_of_lt_of_le hmidhi hhi
      set elt : Std.I64 := nums.val.get ⟨mid.val, hmidlen⟩ with helt
      rw [search_loop_step, hbody]
      have hidx : Aeneas.Std.Slice.index_usize nums mid = ok elt :=
        index_usize_eq nums mid hmidlen
      rw [hidx, bind_ok]
      obtain ⟨mid1, hmid1_ok, hmid1val⟩ :=
        add_eq_ok mid (Std.Usize.ofNat 1 (by have := two_le_cMax; omega))
          (by
            have := UScalar.hmax hi; have := UScalar.hmax mid
            have h1 : (Std.Usize.ofNat 1 (by have := two_le_cMax; omega)).val = 1 := rfl
            omega)
      have h1val : (Std.Usize.ofNat 1 (by have := two_le_cMax; omega)).val = 1 := rfl
      by_cases heq : elt = target
      · -- found: result is ok (hcast mid)
        rw [if_pos heq]
        simp only [lift_eq, bind_ok]
        have h63 : mid.val < 2 ^ 63 := by omega
        have hcastval : (UScalar.hcast Std.IScalarTy.I64 mid).val = (mid.val : ℤ) :=
          hcast_val_of_lt mid h63
        refine ⟨UScalar.hcast Std.IScalarTy.I64 mid, rfl, ⟨?_, ?_, ?_⟩⟩
        · rw [hcastval]; exact_mod_cast hmidlo
        · rw [hcastval]; exact_mod_cast hmidhi
        · intro h
          have htoNat : (UScalar.hcast Std.IScalarTy.I64 mid).val.toNat = mid.val := by
            rw [hcastval]; omega
          have hfin : (⟨(UScalar.hcast Std.IScalarTy.I64 mid).val.toNat, h⟩ :
              Fin nums.val.length) = ⟨mid.val, hmidlen⟩ := by
            apply Fin.ext; exact htoNat
          rw [hfin]; exact helt.trans heq
      · by_cases hlt : elt < target
        · -- target is in the right sub-interval (mid+1, hi)
          rw [if_neg heq, if_pos hlt]
          rw [show (mid + Std.Usize.ofNat 1 (by have := two_le_cMax; omega))
              = ok mid1 from hmid1_ok]
          simp only [bind_ok]
          -- locate the occurrence in [mid1, hi)
          obtain ⟨i, hih, hloi, hihi, hineq⟩ := hocc
          -- i must satisfy mid.val < i
          have hmid_lt_i : mid.val < i := by
            by_contra hle_i
            push_neg at hle_i
            -- i ≤ mid ⇒ get i ≤ get mid = elt < target, contradiction
            have hle2 : (nums.val.get ⟨i, hih⟩ : Std.I64).val ≤ (nums.val.get ⟨mid.val, hmidlen⟩ : Std.I64).val := by
              rcases eq_or_lt_of_le hle_i with heq_i | hlt_i
              · subst heq_i
                exact le_of_eq (by congr 1)
              · exact le_of_lt (hmono i mid hih hmidlen hlt_i)
            have hmid_elt : (nums.val.get ⟨mid.val, hmidlen⟩ : Std.I64).val = elt.val := by rw [helt]
            have hc1 : (nums.val.get ⟨i, hih⟩ : Std.I64).val = target.val := hineq
            have hc2 : elt.val < target.val := hlt
            omega
          have hmid1le_i : mid1.val ≤ i := by rw [hmid1val, h1val]; omega
          have hmid1lt : mid1.val < nums.val.length := lt_of_le_of_lt hmid1le_i hih
          have hmid1hi : mid1.val ≤ hi.val := le_of_lt (lt_of_le_of_lt hmid1le_i hihi)
          have hsize : (hi.val - (mid.val + 1)) < n := by
            have := UScalar.hmax hi; have := UScalar.hmax lo; omega
          have hnR : hi.val - mid1.val ≤ hi.val - (mid.val + 1) := by
            rw [hmid1val, h1val]
          obtain ⟨r, hr_eq, hr_prop⟩ :=
            ih (hi.val - (mid.val + 1)) hsize mid1 hi
              hmid1hi hnR hmid1lt hhi
              ⟨i, hih, hmid1le_i, hihi, hineq⟩
          refine ⟨r, hr_eq, ⟨?_, hr_prop.2.1, hr_prop.2.2⟩⟩
          have hmr : (mid1.val : ℤ) ≤ r.val := hr_prop.1
          have hml : (mid.val : ℤ) < (mid1.val : ℤ) := by rw [hmid1val, h1val]; omega
          have hlo' : (lo.val : ℤ) ≤ mid.val := by exact_mod_cast hmidlo
          omega
        · -- target is in the left sub-interval (lo, mid)
          rw [if_neg heq, if_neg hlt]
          simp only [bind_ok]
          obtain ⟨i, hih, hloi, hihi, hineq⟩ := hocc
          -- i must satisfy i < mid.val
          have hi_lt_mid : i < mid.val := by
            by_contra hge_i
            push_neg at hge_i
            have hge2 : (nums.val.get ⟨mid.val, hmidlen⟩ : Std.I64).val ≤ (nums.val.get ⟨i, hih⟩ : Std.I64).val := by
              rcases eq_or_lt_of_le hge_i with heq_i | hlt_i
              · subst heq_i
                exact le_of_eq (by congr 1)
              · exact le_of_lt (hmono mid i hmidlen hih hlt_i)
            have hmid_elt : (nums.val.get ⟨mid.val, hmidlen⟩ : Std.I64).val = elt.val := by rw [helt]
            have hc1 : (nums.val.get ⟨i, hih⟩ : Std.I64).val = target.val := hineq
            have hcne : elt.val ≠ target.val := by
              intro h
              exact heq (IScalar.val_eq_imp elt target h)
            have hc2 : target.val < elt.val := by
              rcases lt_trichotomy target.val elt.val with h | h | h
              · exact h
              · exact absurd h.symm hcne
              · exact absurd h hlt
            omega
          have hsize : (mid.val - lo.val) < n := by
            have := UScalar.hmax hi; have := UScalar.hmax lo; omega
          obtain ⟨r, hr_eq, hr_prop⟩ :=
            ih (mid.val - lo.val) hsize lo mid
              hmidlo (by omega) hlo (by omega)
              ⟨i, hih, hloi, hi_lt_mid, hineq⟩
          refine ⟨r, hr_eq, ⟨hr_prop.1, ?_, hr_prop.2.2⟩⟩
          have hmh : (mid.val : ℤ) < (hi.val : ℤ) := by exact_mod_cast hmidhi
          have hrm : (r.val : ℤ) < (mid.val : ℤ) := hr_prop.2.1
          omega
    · -- lo = hi: interval empty, but occurrence forces contradiction
      obtain ⟨i, hih, hloi, hihi, hineq⟩ := hocc
      have hgeval : hi.val ≤ lo.val := (UScalar.le_equiv hi lo).mp hge
      exact absurd (lt_of_le_of_lt hloi hihi) (by omega)

end Aegis.Search.Correctness

end -- Aegis.Search.Code.Correctness

/-!
# Specifications of `Aegis.Search.search`

LeetCode problem `binary-search`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Search

def entry (nums : Slice Std.I64) (i : ℕ) (h : i < nums.val.length) : ℤ :=
  (nums.val.get ⟨i, h⟩).val

def SortedStrict (nums : Slice Std.I64) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < nums.val.length),
    entry nums i (Nat.lt_trans (Nat.lt_succ_self i) h) < entry nums (i + 1) h

def Occurs (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  ∃ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val

def Pre (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  1 ≤ nums.val.length ∧
  nums.val.length ≤ 10000 ∧
  SortedStrict nums ∧
  (∀ (i : ℕ) (h : i < nums.val.length),
      -10000 ≤ entry nums i h ∧ entry nums i h ≤ 10000) ∧
  -10000 ≤ target.val ∧
  target.val ≤ 10000

/-- The function returns a result r and the following holds. If there exists an index i with 0 <= i < len(nums) and nums[i] = target, then 0 <= r < len(nums) and nums[r] = target. If no such index exists, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_1 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1) := by
  obtain ⟨hlen1, hlen2, hsorted, _hrange, _htarget1, _htarget2⟩ := hpre
  -- full strict monotonicity from the adjacent condition
  have hmono : ∀ (i j : ℕ) (hi : i < nums.val.length) (hj : j < nums.val.length),
      i < j → (nums.val.get ⟨i, hi⟩ : Std.I64).val < (nums.val.get ⟨j, hj⟩ : Std.I64).val := by
    apply Aegis.Search.Correctness.mono_of_adjacent
    intro i hi
    exact hsorted i hi
  have hlen : nums.val.length < 2 ^ 63 := by omega
  -- run the loop correctness with lo = 0, hi = len
  have hsearch : Aegis.Search.search nums target
      = Aegis.Search.search_loop nums target 0#usize (Slice.len nums) := rfl
  by_cases hocc : Occurs nums target
  · -- occurrence: use the "found" lemma
    obtain ⟨i, hi, hineq⟩ := hocc
    obtain ⟨r, hr_eq, hr_lo, hr_hi, hr_match⟩ :=
      Aegis.Search.Correctness.search_loop_found nums target hmono hlen
        (Slice.len nums) 0#usize (Slice.len nums)
        (by simp) (by simp) (by exact_mod_cast hlen1) (le_refl _)
        ⟨i, hi, by simp, hi, hineq⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [hsearch]; exact hr_eq
    · intro _
      refine ⟨by simpa using hr_lo, by simpa using hr_hi, ?_⟩
      intro h
      exact congrArg Aeneas.Std.IScalar.val (hr_match h)
    · intro hnoocc
      exact absurd ⟨i, hi, hineq⟩ hnoocc
  · -- no occurrence: use the general lemma, which yields r.val = -1
    obtain ⟨r, hr_eq, hr_prop⟩ :=
      Aegis.Search.Correctness.search_loop_exists nums target hmono hlen
        (Slice.len nums) 0#usize (Slice.len nums)
        (by simp) (by simp) (by exact_mod_cast hlen1) (le_refl _)
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [hsearch]; exact hr_eq
    · intro hocc'
      exact absurd hocc' hocc
    · intro _
      rcases hr_prop with ⟨h1, h2, h3⟩ | h
      · -- found element gives an occurrence, contradiction
        have hlen_eq : (Slice.len nums).val = nums.val.length := rfl
        have htoNat : r.val.toNat < nums.val.length := by
          have hge : (0 : ℤ) ≤ r.val := h1
          have hlt : r.val < ((Slice.len nums).val : ℤ) := h2
          omega
        exact absurd ⟨r.val.toNat, htoNat, congrArg Aeneas.Std.IScalar.val (h3 htoNat)⟩ hocc
      · exact h

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1)) := by
  sorry

/-- The function returns a result r; it does not fail with overflow, out-of-bounds access, or panic.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_2 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r) := by
  sorry

/-- Whenever the function returns a result r, either r = -1 or 0 <= r < len(nums).
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_3 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ)) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ))) := by
  sorry

/-- Whenever the function returns a result r and r != -1, then 0 <= r < len(nums) and nums[r] = target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_4 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val)) := by
  sorry

/-- Whenever the function returns a result r and target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_5 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1) := by
  sorry

/-- Whenever the function returns a result r and r = -1, then target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_6 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) := by
  sorry

/-- Whenever the function returns a result r, target occurs in nums (there exists i with 0 <= i < len(nums) and nums[i] = target) if and only if r != -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_7 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1)) := by
  sorry

/-- Whenever the function returns a result r and target occurs in nums, then for every i with 0 <= i < len(nums), if nums[i] = target then r = i.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_8 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ)) := by
  sorry

/-- Whenever the function returns a result r with 0 <= r < len(nums), then for every i with 0 <= i < r, nums[i] < target, and for every i with r < i < len(nums), target < nums[i].
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_9 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h)) := by
  sorry

end AegisSpec.Search
