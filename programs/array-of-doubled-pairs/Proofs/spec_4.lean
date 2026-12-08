import Aegis.CanReorderDoubled.Code.Funs

/-
Proof of `spec_4` (array-of-doubled-pairs).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.CanReorderDoubled.can_reorder_doubled`

LeetCode problem `array-of-doubled-pairs`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CanReorderDoubled

  def sliceVals (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

  def countOf (l : List ℤ) (v : ℤ) : ℕ := l.countP (fun x => decide (x = v))

  def occ (arr : Slice Std.I64) (v : ℤ) : ℕ := countOf (sliceVals arr) v

  def IsDoubledPairs (b : List ℤ) : Prop :=
    ∀ (i : ℕ) (h : i < b.length / 2), b[2 * i + 1]'(by omega) = 2 * b[2 * i]'(by omega)

  /-- The function returns a result r and r = true if and only if there exists a list b of length len(arr) such that (1) b is a permutation of arr, i.e. for every integer v the number of indices i with b[i] = v equals the number of indices j with arr[j] = v, and (2) for every i with 0 <= i < len(arr)/2, b[2*i+1] = 2 * b[2*i].
    Preconditions: arr is a slice of 64-bit integers with 2 <= len(arr) <= 30000, len(arr) is even, and for every i with 0 <= i < len(arr), -100000 <= arr[i] <= 100000. -/
  theorem spec_1 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r ∧
        (r = true ↔ ∃ b : List ℤ,
          b.length = arr.val.length ∧
          (∀ v : ℤ, countOf b v = occ arr v) ∧
          IsDoubledPairs b) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r ∧
          (r = true ↔ ∃ b : List ℤ,
            b.length = arr.val.length ∧
            (∀ v : ℤ, countOf b v = occ arr v) ∧
            IsDoubledPairs b)) := by
    sorry

  /-- For every arr satisfying the preconditions, the function returns a result r (a Bool); it does not fail, panic, or overflow.
    Preconditions: arr is a slice of 64-bit integers with 2 <= len(arr) <= 30000, len(arr) is even, and for every i with 0 <= i < len(arr), -100000 <= arr[i] <= 100000. -/
  theorem spec_2 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r) := by
    sorry

  /-- If can_reorder_doubled arr returns r and can_reorder_doubled arr' returns r', then r = r'.
    Preconditions: arr and arr' are slices satisfying the input constraints (2 <= len(arr), len(arr') <= 30000, even lengths, all entries in [-100000,100000]), and arr' is a permutation of arr, i.e. for every integer v the number of occurrences of v in arr' equals the number of occurrences of v in arr. -/
  theorem spec_3 (arr arr' : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
      (hlen_lower' : 2 ≤ arr'.val.length) (hlen_upper' : arr'.val.length ≤ 30000)
      (hlen_even' : arr'.val.length % 2 = 0)
      (hbound' : ∀ (i : ℕ) (h : i < arr'.val.length),
        -100000 ≤ (arr'.val[i]'h).val ∧ (arr'.val[i]'h).val ≤ 100000)
      (hperm : ∀ v : ℤ, occ arr' v = occ arr v) :
      ∀ (r r' : Bool), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r →
        Aegis.CanReorderDoubled.can_reorder_doubled arr' = ok r' → r = r' := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (arr arr' : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
        (hlen_lower' : 2 ≤ arr'.val.length) (hlen_upper' : arr'.val.length ≤ 30000)
        (hlen_even' : arr'.val.length % 2 = 0)
        (hbound' : ∀ (i : ℕ) (h : i < arr'.val.length),
          -100000 ≤ (arr'.val[i]'h).val ∧ (arr'.val[i]'h).val ≤ 100000)
        (hperm : ∀ v : ℤ, occ arr' v = occ arr v), ∀ (r r' : Bool), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r →
          Aegis.CanReorderDoubled.can_reorder_doubled arr' = ok r' → r = r') := by
    sorry

  namespace Spec4Helpers

  noncomputable def usVal (k : Nat) (h : k ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      Std.Usize :=
    Aeneas.Std.Usize.ofNat k h

  theorem usVal_val (k : Nat) (h : k ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      (usVal k h).val = k := rfl

  theorem usVal_zeros (u : Std.Usize) (h : u.val ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      usVal u.val h = u := by
    unfold usVal; rfl

  theorem checkBounds_eq_true (m : Nat) (hm : m < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize)) :
      Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize m = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    exact decide_eq_true_eq.mpr hm

  theorem cMax_eq : Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize = 4294967295 := by
    simp only [Aeneas.Std.UScalar.cMax, Aeneas.Std.UScalar.rMax, Aeneas.Std.U32.rMax]

  theorem add_one_eq (a : Std.Usize)
      (ha_lt : a.val + 1 < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize))
      (ha_cmax : a.val + 1 ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      a + Aeneas.Std.Usize.ofNat 1 (by decide) = ok (usVal (a.val + 1) ha_cmax) := by
    have h1 : a + Aeneas.Std.Usize.ofNat 1 (by decide) = Aeneas.Std.Result.ofOption
        (Aeneas.Std.UScalar.tryMkOpt Std.UScalarTy.Usize (a.val + 1))
        Aeneas.Std.Error.integerOverflow := rfl
    have h2 : Aeneas.Std.UScalar.tryMkOpt Std.UScalarTy.Usize (a.val + 1)
        = some (usVal (a.val + 1) ha_cmax) := by
      unfold Aeneas.Std.UScalar.tryMkOpt usVal
      rw [dif_pos (checkBounds_eq_true (a.val + 1) ha_lt)]
    rw [h1, h2]
    rfl

  theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
      loop body x = (do
        let r ← body x
        match r with
          | ControlFlow.cont x => loop body x
          | ControlFlow.done x => ok x) := by
    conv_lhs => unfold loop
    rfl

  theorem slice_index_usize_eq {α} (arr : Slice α) (i : Std.Usize)
      (hi : i.val < arr.val.length) :
      Slice.index_usize arr i = ok arr.val[i] := by
    unfold Slice.index_usize
    have hget : arr[i]? = some arr.val[i] := List.getElem?_eq_getElem hi
    rw [hget]

  theorem body_step (arr : Slice Std.I64) (n : Std.Usize) (zeros : Std.Usize)
      (pos : alloc.vec.Vec Std.I64) (neg : alloc.vec.Vec Std.I64) (i : Std.Usize)
      (hi : i < n) (hi' : i.val < arr.val.length)
      (hz : (arr.val[i]'hi').val = 0)
      (hltri : i.val + 1 < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize))
      (hltriZ : zeros.val + 1 < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize))
      (hcmaxi : i.val + 1 ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize)
      (hczeros : zeros.val + 1 ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      Aegis.CanReorderDoubled.can_reorder_doubled_loop.body arr n zeros pos neg i =
        ok (ControlFlow.cont
          (usVal (zeros.val + 1) hczeros, pos, neg, usVal (i.val + 1) hcmaxi)) := by
    unfold Aegis.CanReorderDoubled.can_reorder_doubled_loop.body
    have hx : arr.val[i] = (0 : ℤ)#i64 := by
      apply IScalar.val_eq_imp
      simpa using hz
    rw [if_pos hi, slice_index_usize_eq arr i hi']
    simp only [bind_ok]
    rw [if_pos hx]
    rw [add_one_eq zeros hltriZ hczeros, add_one_eq i hltri hcmaxi]
    simp only [bind_ok]
    rfl

  theorem loop_eq (arr : Slice Std.I64) (n : Std.Usize) :
      ∀ (k : Nat) (hzero : ∀ (j : ℕ) (hj : j < arr.val.length), (arr.val[j]'hj).val = 0)
        (zeros : Std.Usize) (pos neg : alloc.vec.Vec Std.I64) (i : Std.Usize)
        (hik : i.val + k = n.val) (hnbound : n.val ≤ 30000) (hnlen : n.val = arr.val.length)
        (hbound : zeros.val + k ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize),
        loop
          (fun (s : Std.Usize × alloc.vec.Vec Std.I64 × alloc.vec.Vec Std.I64 × Std.Usize) =>
            Aegis.CanReorderDoubled.can_reorder_doubled_loop.body arr n s.1 s.2.1 s.2.2.1 s.2.2.2)
          (zeros, pos, neg, i) =
          ok (usVal (zeros.val + k) hbound, pos, neg) := by
    intro k
    induction k with
    | zero =>
      intro hzero zeros pos neg i hik hnbound hnlen hbound
      have hin : ¬ (i < n) := by
        intro hlt
        have : i.val < n.val := hlt
        omega
      have hival : i.val = n.val := by omega
      have hbody : Aegis.CanReorderDoubled.can_reorder_doubled_loop.body arr n zeros pos neg i
          = ok (ControlFlow.done (zeros, pos, neg)) := by
        unfold Aegis.CanReorderDoubled.can_reorder_doubled_loop.body
        rw [if_neg hin]
      rw [loop_unfold]
      simp only [hbody]
      have heq : usVal (zeros.val + 0) hbound = zeros := by
        apply UScalar.val_eq_imp_iff.mpr
        rw [usVal_val]; simp
      rw [heq]
      simp only [bind_ok]
    | succ k ih =>
      intro hzero zeros pos neg i hik hnbound hnlen hbound
      have hi : i < n := by
        have : i.val < n.val := by omega
        exact this
      have hi' : i.val < arr.val.length := by
        rw [← hnlen]; omega
      have hnbound30000 : n.val ≤ 30000 := hnbound
      have hnlen_eq : n.val = arr.val.length := hnlen
      have hnpos : n.val ≤ 4294967295 := hnbound30000.trans (by norm_num)
      have hcmaxge : (4294967295 : Nat) ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize := by
        rw [cMax_eq]
      have hnum : 32 ≤ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
        rcases System.Platform.numBits_eq with h | h <;>
          rw [show Std.UScalarTy.numBits Std.UScalarTy.Usize = System.Platform.numBits from rfl] <;>
          omega
      have hlti : i.val + 1 < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize) := by
        have h1 : i.val + 1 ≤ n.val := by omega
        have h32 : (30000 : Nat) < 2 ^ 32 := by norm_num
        calc i.val + 1 ≤ n.val := h1
          _ ≤ 30000 := hnbound30000
          _ < 2 ^ 32 := h32
          _ ≤ 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
              apply Nat.pow_le_pow_right (by norm_num) hnum
      have hltiZ : zeros.val + 1 < 2 ^ (Std.UScalarTy.numBits Std.UScalarTy.Usize) := by
        have hle : zeros.val + 1 ≤ zeros.val + (k + 1) := by omega
        have hcmax : zeros.val + (k + 1) ≤ 4294967295 := by
          rw [← cMax_eq]; exact hbound
        have h32 : (4294967295 : Nat) < 2 ^ 32 := by norm_num
        calc zeros.val + 1 ≤ zeros.val + (k + 1) := hle
          _ ≤ 4294967295 := hcmax
          _ < 2 ^ 32 := h32
          _ ≤ 2 ^ Std.UScalarTy.numBits Std.UScalarTy.Usize := by
              apply Nat.pow_le_pow_right (by norm_num) hnum
      have hcmaxi : i.val + 1 ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize := by
        have h1 : i.val + 1 ≤ n.val := by omega
        omega
      have hczeros : zeros.val + 1 ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize := by
        have hcmax : zeros.val + (k + 1) ≤ 4294967295 := by
          rw [← cMax_eq]; exact hbound
        omega
      have hstep := body_step arr n zeros pos neg i hi hi' (hzero i hi') hlti hltiZ hcmaxi hczeros
      rw [loop_unfold]
      simp only [hstep, bind_ok]
      have key := ih hzero (usVal (zeros.val + 1) hczeros) pos neg (usVal (i.val + 1) hcmaxi)
        (by simp only [usVal_val]; omega) hnbound hnlen_eq
        (by simp only [usVal_val]; omega)
      rw [key]
      congr 2
      apply UScalar.val_eq_imp_iff.mpr
      simp only [usVal_val]
      omega

  theorem sorted_asc_loop0_empty (v : Slice Std.I64) (w : alloc.vec.Vec Std.I64)
      (i : Std.Usize) :
      Aegis.CanReorderDoubled.sorted_asc_loop0 v 0#usize w i = ok w := by
    unfold Aegis.CanReorderDoubled.sorted_asc_loop0
    rw [loop_unfold]
    unfold Aegis.CanReorderDoubled.sorted_asc_loop0.body
    have hni : ¬ (i < (0#usize)) := by
      intro h
      have : i.val < (0#usize).val := h
      simp at this
    simp only [hni, if_false, bind_ok]

  theorem sorted_asc_empty_slice :
      Aegis.CanReorderDoubled.sorted_asc (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64))
      = ok (alloc.vec.Vec.new Std.I64) := by
    unfold Aegis.CanReorderDoubled.sorted_asc
    have hlen : Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)) = (0#usize) := by
      apply UScalar.val_eq_imp_iff.mpr
      show (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)).val.length = (0#usize).val
      rfl
    simp only [hlen]
    have hloop : Aegis.CanReorderDoubled.sorted_asc_loop0
      (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)) 0#usize
      (alloc.vec.Vec.new Std.I64) 0#usize = ok (alloc.vec.Vec.new Std.I64) :=
      sorted_asc_loop0_empty _ _ _
    rw [hloop]
    simp only [bind_ok]
    rw [if_pos (by decide)]

  theorem check_group_empty_slice :
      Aegis.CanReorderDoubled.check_group
      (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)) = ok true := by
    unfold Aegis.CanReorderDoubled.check_group
    have hlen : Slice.len (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)) = (0#usize) := by
      apply UScalar.val_eq_imp_iff.mpr
      show (alloc.vec.Vec.deref (alloc.vec.Vec.new Std.I64)).val.length = (0#usize).val
      rfl
    simp only [hlen]
    norm_num
    have h0 : (0#usize) % (2#usize) = ok (0#usize) := rfl
    rw [h0]
    simp only [bind_ok]
    simp only [show ((0#usize).val = 0) from rfl, if_true]

  theorem usVal_mod_two (m : Nat) (h : m ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize) :
      (usVal m h) % (2#usize) = ok (usVal (m % 2) (by omega)) := by
    unfold usVal
    rfl

  end Spec4Helpers

  /-- The function returns true.
    Preconditions: arr satisfies the input constraints and for every i with 0 <= i < len(arr), arr[i] = 0. -/
  theorem spec_4 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
      (hzero : ∀ (i : ℕ) (h : i < arr.val.length), (arr.val[i]'h).val = 0) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true := by
    unfold Aegis.CanReorderDoubled.can_reorder_doubled
    set n : Std.Usize := Slice.len arr with hn_def
    have hnlen : n.val = arr.val.length := by rw [hn_def]; rfl
    have hnbound : n.val ≤ 30000 := by rw [hnlen]; exact hlen_upper
    have hcmaxge : (4294967295 : Nat) ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize := by
      rw [Spec4Helpers.cMax_eq]
    have hloop_eq := Spec4Helpers.loop_eq arr n arr.val.length hzero
      (0#usize) (alloc.vec.Vec.new Std.I64) (alloc.vec.Vec.new Std.I64) (0#usize)
      (by show (0#usize).val + arr.val.length = n.val; simp [hnlen]) hnbound hnlen
      (by show (0#usize).val + arr.val.length ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize;
           have : (0#usize).val = 0 := rfl; rw [this]; omega)
    simp only [Aegis.CanReorderDoubled.can_reorder_doubled_loop]
    rw [hloop_eq]
    simp only [bind_ok]
    have hmod : (Spec4Helpers.usVal ((0#usize).val + arr.val.length)
        (by show (0#usize).val + arr.val.length ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize;
             have : (0#usize).val = 0 := rfl; rw [this]; omega)) % (2#usize)
        = ok (0#usize) := by
      rw [Spec4Helpers.usVal_mod_two]
      congr 1
      apply UScalar.val_eq_imp_iff.mpr
      show ((0#usize).val + arr.val.length) % 2 = (0#usize).val
      simp [hlen_even]
    change (do
      let i ← (Spec4Helpers.usVal ((0#usize).val + arr.val.length)
          (by show (0#usize).val + arr.val.length ≤ Aeneas.Std.UScalar.cMax Std.UScalarTy.Usize;
               have : (0#usize).val = 0 := rfl; rw [this]; omega)) % 2#usize
      if (i != 0#usize) = true then ok false
      else do
        let pos_sorted ← Aegis.CanReorderDoubled.sorted_asc
          (alloc.vec.Vec.new Std.I64).deref
        let neg_sorted ← Aegis.CanReorderDoubled.sorted_asc
          (alloc.vec.Vec.new Std.I64).deref
        let ok_pos ← Aegis.CanReorderDoubled.check_group pos_sorted.deref
        if ok_pos = true then
            Aegis.CanReorderDoubled.check_group neg_sorted.deref
        else ok false) = ok true
    rw [hmod]
    simp only [bind_ok]
    rw [if_neg (by decide)]
    simp only [Spec4Helpers.sorted_asc_empty_slice, Spec4Helpers.check_group_empty_slice,
      bind_ok]
    rfl

  theorem spec_4_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
        (hzero : ∀ (i : ℕ) (h : i < arr.val.length), (arr.val[i]'h).val = 0), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true) := by
    sorry

  /-- The function returns false.
    Preconditions: arr satisfies the input constraints and the number of indices i with 0 <= i < len(arr) and arr[i] = 0 is odd. -/
  theorem spec_5 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
      (hodd : occ arr 0 % 2 = 1) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
        (hodd : occ arr 0 % 2 = 1), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok false) := by
    sorry

  /-- Whenever the function returns true on arr, the mathematical sum sum_{i=0}^{len(arr)-1} arr[i] is divisible by 3.
    Preconditions: arr satisfies the input constraints. -/
  theorem spec_6 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        (3 : ℤ) ∣ (sliceVals arr).sum := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          (3 : ℤ) ∣ (sliceVals arr).sum) := by
    sorry

  /-- The function returns true if and only if arr[0] = 2 * arr[1] or arr[1] = 2 * arr[0].
    Preconditions: arr satisfies the input constraints and len(arr) = 2. -/
  theorem spec_7 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
      (hlen : arr.val.length = 2) :
      ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r ∧
        (r = true ↔
          (arr.val[0]'(by omega)).val = 2 * (arr.val[1]'(by omega)).val ∨
          (arr.val[1]'(by omega)).val = 2 * (arr.val[0]'(by omega)).val) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
        (hlen : arr.val.length = 2), ∃ r, Aegis.CanReorderDoubled.can_reorder_doubled arr = ok r ∧
          (r = true ↔
            (arr.val[0]'(by omega)).val = 2 * (arr.val[1]'(by omega)).val ∨
            (arr.val[1]'(by omega)).val = 2 * (arr.val[0]'(by omega)).val)) := by
    sorry

  /-- Whenever the function returns true on arr, there exists a list c of length len(arr)/2 such that for every integer v, the number of indices i with arr[i] = v equals the number of indices j with c[j] = v plus the number of indices j with 2*c[j] = v.
    Preconditions: arr satisfies the input constraints. -/
  theorem spec_8 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        ∃ c : List ℤ, c.length = arr.val.length / 2 ∧
          ∀ v : ℤ, occ arr v = countOf c v + countOf (c.map (fun x => 2 * x)) v := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          ∃ c : List ℤ, c.length = arr.val.length / 2 ∧
            ∀ v : ℤ, occ arr v = countOf c v + countOf (c.map (fun x => 2 * x)) v) := by
    sorry

  /-- Whenever the function returns true on arr, it returns true on arr'.
    Preconditions: arr satisfies the input constraints and len(arr) <= 29998; a is an integer with -50000 <= a <= 50000; arr' is a slice satisfying the input constraints whose multiset is the multiset of arr together with one additional occurrence of a and one additional occurrence of 2*a. -/
  theorem spec_9 (arr arr' : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
      (hlen_thin : arr.val.length ≤ 29998)
      (a : ℤ) (ha_lower : -50000 ≤ a) (ha_upper : a ≤ 50000)
      (hlen_lower' : 2 ≤ arr'.val.length) (hlen_upper' : arr'.val.length ≤ 30000)
      (hlen_even' : arr'.val.length % 2 = 0)
      (hbound' : ∀ (i : ℕ) (h : i < arr'.val.length),
        -100000 ≤ (arr'.val[i]'h).val ∧ (arr'.val[i]'h).val ≤ 100000)
      (hms : ∀ v : ℤ,
        occ arr' v = occ arr v + (if v = a then 1 else 0) + (if v = 2 * a then 1 else 0)) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        Aegis.CanReorderDoubled.can_reorder_doubled arr' = ok true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (arr arr' : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000)
        (hlen_thin : arr.val.length ≤ 29998)
        (a : ℤ) (ha_lower : -50000 ≤ a) (ha_upper : a ≤ 50000)
        (hlen_lower' : 2 ≤ arr'.val.length) (hlen_upper' : arr'.val.length ≤ 30000)
        (hlen_even' : arr'.val.length % 2 = 0)
        (hbound' : ∀ (i : ℕ) (h : i < arr'.val.length),
          -100000 ≤ (arr'.val[i]'h).val ∧ (arr'.val[i]'h).val ≤ 100000)
        (hms : ∀ v : ℤ,
          occ arr' v = occ arr v + (if v = a then 1 else 0) + (if v = 2 * a then 1 else 0)), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          Aegis.CanReorderDoubled.can_reorder_doubled arr' = ok true) := by
    sorry

  /-- Whenever the function returns true on arr, for every integer x that is odd and nonzero, the number of indices i with arr[i] = x is at most the number of indices i with arr[i] = 2*x.
    Preconditions: arr satisfies the input constraints. -/
  theorem spec_10 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        ∀ x : ℤ, Odd x → x ≠ 0 → occ arr x ≤ occ arr (2 * x) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          ∀ x : ℤ, Odd x → x ≠ 0 → occ arr x ≤ occ arr (2 * x)) := by
    sorry

  /-- Whenever the function returns true on arr, the number of indices i with 0 <= i < len(arr) and arr[i] > 0 is even.
    Preconditions: arr satisfies the input constraints. -/
  theorem spec_11 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        ((sliceVals arr).countP (fun x => decide (0 < x))) % 2 = 0 := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          ((sliceVals arr).countP (fun x => decide (0 < x))) % 2 = 0) := by
    sorry

  /-- Whenever the function returns true on arr, for every even integer x, the number of indices i with arr[i] = x is at most the number of indices i with arr[i] = 2*x plus the number of indices i with arr[i] = x/2.
    Preconditions: arr satisfies the input constraints. -/
  theorem spec_12 (arr : Slice Std.I64)
      (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
      (hlen_even : arr.val.length % 2 = 0)
      (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
        -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000) :
      Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
        ∀ x : ℤ, Even x → occ arr x ≤ occ arr (2 * x) + occ arr (x / 2) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 2 ≤ arr.val.length) (hlen_upper : arr.val.length ≤ 30000)
        (hlen_even : arr.val.length % 2 = 0)
        (hbound : ∀ (i : ℕ) (h : i < arr.val.length),
          -100000 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 100000), Aegis.CanReorderDoubled.can_reorder_doubled arr = ok true →
          ∀ x : ℤ, Even x → occ arr x ≤ occ arr (2 * x) + occ arr (x / 2)) := by
    sorry

  end AegisSpec.CanReorderDoubled
