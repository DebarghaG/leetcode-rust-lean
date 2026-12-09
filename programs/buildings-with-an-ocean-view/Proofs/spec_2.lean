import Aegis.FindBuildings.Code.Funs
import Aeneas
import Aeneas.Std

/-
Proof of `spec_2` (buildings-with-an-ocean-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindBuildingsSpec

open Aeneas Aeneas Std Aegis.FindBuildings

namespace Aegis.FindBuildings.Spec

/-- In-bounds slice indexing returns `ok`. -/
theorem index_usize_ok {α : Type u} (s : Aeneas.Std.Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) :
    s.index_usize i = Result.ok (s[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have : s[i]? = some s[i] := by
    exact List.getElem?_eq_getElem h
  rw [this]

/-- Subtraction by one succeeds (returns `ok`) when the value is positive. -/
theorem sub_one_ok (i : Std.Usize) (h : 1 ≤ i.val) :
    ∃ i1 : Std.Usize, (i - 1#usize : Result (UScalar Std.UScalarTy.Usize)) = Result.ok i1
      ∧ i1.val < i.val := by
  rw [show (i - 1#usize : Result (UScalar Std.UScalarTy.Usize))
        = Aeneas.Std.UScalar.sub i (1#usize) from rfl]
  unfold Aeneas.Std.UScalar.sub
  have hlt : ¬ ((i.val : Nat) < ((1#usize : UScalar Std.UScalarTy.Usize).val : Nat)) := by
    have hone : ((1#usize : UScalar Std.UScalarTy.Usize)).val = 1 := by decide
    omega
  rw [if_neg hlt]
  refine ⟨_, rfl, ?_⟩
  have hb : i.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax i
  have hone : ((1#usize : UScalar Std.UScalarTy.Usize)).val = 1 := by decide
  show (((BitVec.ofNat UScalarTy.Usize.numBits
      ((i.val - ((1#usize : UScalar Std.UScalarTy.Usize).val)) : Nat))).toNat) < i.val
  rw [BitVec.toNat_ofNat]
  have hle : (i.val - ((1#usize : UScalar Std.UScalarTy.Usize).val)) % 2 ^ UScalarTy.Usize.numBits
      ≤ i.val - 1 := Nat.mod_le _ _
  omega

/-- `Usize.max` is large: any reasonably small natural number is `≤ Usize.max`. -/
theorem small_le_usize_max (k : Nat) (hk : k ≤ 100000) : k ≤ Usize.max := by
  have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    rw [← UScalar.max_USize_eq, UScalar.max_def, UScalarTy.Usize_numBits_eq]
  have hbits : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
  have h2 : (2 : Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by norm_num) hbits
  have : (100000 : Nat) < 2 ^ 32 := by norm_num
  omega

/-- Push on a vector of bounded length succeeds. -/
theorem push_ok {α : Type u} (v : alloc.vec.Vec α) (x : α)
    (hb : v.length + 1 ≤ Usize.max) :
    alloc.vec.Vec.push v x =
      Result.ok (alloc.vec.Vec.from ((↑v : List α).concat x) (by
        rw [List.length_concat]; omega)) := by
  have hcond : (decide ((↑v : List α).length + 1 ≤ U32.max) ||
      decide ((↑v : List α).length + 1 ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true]; right; rw [decide_eq_true_eq]; omega
  unfold alloc.vec.Vec.push
  rw [dif_pos hcond]

/-- The body of loop0, computed when `i > 0`. -/
theorem body0_pos (heights : Aeneas.Std.Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) (hi : 0 < i.val) :
    find_buildings_loop0.body heights rev max_right i =
      (do let i1 ← i - 1#usize
          let h ← heights.index_usize i1
          if h > max_right then
            do let i2 ← lift (UScalar.hcast IScalarTy.I64 i1)
              let rev_indices1 ← rev.push i2
              Result.ok (ControlFlow.cont (rev_indices1, h, i1))
            else Result.ok (ControlFlow.cont (rev, max_right, i1))) := by
  unfold find_buildings_loop0.body
  rw [if_pos (show i > 0#usize by exact hi)]

/-- The body of loop0, fully computed when `i > 0`, given the subtraction and
    indexing results. -/
theorem body0_pos_full (heights : Aeneas.Std.Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) (hi : 0 < i.val) (i1 : Std.Usize)
    (hi1 : (i - 1#usize : Result (UScalar Std.UScalarTy.Usize)) = Result.ok i1)
    (h : Std.I64) (hh : heights.index_usize i1 = Result.ok h) :
    find_buildings_loop0.body heights rev max_right i =
      (if h > max_right then
        (do let i2 ← lift (UScalar.hcast IScalarTy.I64 i1)
            let rev_indices1 ← rev.push i2
            Result.ok (ControlFlow.cont (rev_indices1, h, i1)))
      else Result.ok (ControlFlow.cont (rev, max_right, i1))) := by
  rw [body0_pos heights rev max_right i hi, hi1]
  simp only [bind_ok]
  rw [hh]
  simp only [bind_ok]

/-- The body of loop0, computed when `i = 0`. -/
theorem body0_neg (heights : Aeneas.Std.Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) (hi : i.val = 0) :
    find_buildings_loop0.body heights rev max_right i
      = Result.ok (ControlFlow.done rev) := by
  unfold find_buildings_loop0.body
  rw [if_neg (show ¬ (i > 0#usize) by simp; omega)]

/-- One unfolding step of `find_buildings_loop0`. -/
theorem loop0_step (heights : Aeneas.Std.Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) :
    find_buildings_loop0 heights rev max_right i =
      (do let r ← find_buildings_loop0.body heights rev max_right i
          match r with
            | ControlFlow.cont (a, b, c) =>
                find_buildings_loop0 heights a b c
            | ControlFlow.done x => Result.ok x) := by
  conv_lhs => unfold find_buildings_loop0 loop
  dsimp only [find_buildings_loop0]
  congr 1
  ext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The length of a vector pushed with one element. -/
theorem len_push_eq {α : Type u} (v : alloc.vec.Vec α) (x : α)
    (hb : v.length + 1 ≤ Usize.max) :
    (alloc.vec.Vec.from ((↑v : List α).concat x) (by rw [List.length_concat]; omega)).length
      = v.length + 1 := by
  have hval : (↑(alloc.vec.Vec.from ((↑v : List α).concat x)
        (by rw [List.length_concat]; omega)) : List α)
      = (↑v : List α).concat x := alloc.vec.Vec.from_val _ _
  show (↑(alloc.vec.Vec.from ((↑v : List α).concat x)
        (by rw [List.length_concat]; omega)) : List α).length = v.length + 1
  rw [hval, List.length_concat]

/-- `find_buildings_loop0` terminates and returns `ok`, under the size invariant. -/
theorem loop0_ok (heights : Aeneas.Std.Slice Std.I64) (hlen : heights.val.length ≤ 100000) :
    ∀ (m : Nat) (rev : alloc.vec.Vec Std.I64) (max_right : Std.I64) (i : Std.Usize),
      i.val = m → rev.length + i.val ≤ heights.val.length →
      ∃ rev', find_buildings_loop0 heights rev max_right i = Result.ok rev' ∧
        rev.length ≤ rev'.length ∧ rev'.length ≤ heights.val.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro rev max_right i himeq hbound
    rw [loop0_step heights rev max_right i]
    -- compute the body
    by_cases hi : i.val = 0
    · -- done case
      rw [body0_neg heights rev max_right i hi]
      refine ⟨rev, by simp, _root_.le_refl _, ?_⟩
      omega
    · -- i > 0 case
      have hi0 : 0 < i.val := Nat.pos_of_ne_zero hi
      obtain ⟨i1, hi1, hi1lt⟩ := sub_one_ok i (Nat.one_le_iff_ne_zero.mpr hi)
      -- index in bounds
      have hi1le : i.val ≤ heights.val.length := by omega
      have hi1lt' : i1.val < i.val := hi1lt
      have hi1len : i1.val < heights.val.length :=
        _root_.lt_of_lt_of_le hi1lt' hi1le
      have hidx := index_usize_ok heights i1 hi1len
      rw [body0_pos_full heights rev max_right i hi0 i1 hi1 _ hidx]
      have hilt : i1.val < m := by rw [← himeq]; exact hi1lt
      by_cases hcase : heights[i1] > max_right
      · rw [if_pos hcase]
        -- push succeeds; collapse the `lift` and resolve the push
        have hrevlen : rev.length + 1 ≤ Usize.max := by
          have hsmall := small_le_usize_max (rev.length + 1) (by omega)
          exact hsmall
        set i2 : Std.I64 := UScalar.hcast IScalarTy.I64 i1 with hi2def
        simp only [lift, bind_ok]
        rw [push_ok rev i2 hrevlen]
        simp only [bind_ok]
        -- recurse on i1; its value is i1.val < m
        have hrevlen2 : ((↑rev : List Std.I64).concat i2).length ≤ Usize.max := by
          rw [List.length_concat]; exact hrevlen
        set rev2 : alloc.vec.Vec Std.I64 :=
          alloc.vec.Vec.from ((↑rev : List Std.I64).concat i2) hrevlen2 with hrev2def
        have hlen : rev2.length = rev.length + 1 := by
          rw [hrev2def]
          exact len_push_eq rev i2 hrevlen
        have hbound' : rev2.length + i1.val ≤ heights.val.length := by
          rw [hlen]; omega
        obtain ⟨rev', heq, hle1, hle2⟩ := ih i1.val hilt rev2 (heights[i1]) i1 rfl hbound'
        refine ⟨rev', ?_, ?_, ?_⟩
        · exact heq
        · have hpush : rev.length ≤ rev2.length := by rw [hlen]; omega
          exact _root_.le_trans hpush hle1
        · exact hle2
      · -- no push
        rw [if_neg hcase]
        have hbound' : rev.length + i1.val ≤ heights.val.length := by omega
        obtain ⟨rev', heq, hle1, hle2⟩ := ih i1.val hilt rev max_right i1 rfl hbound'
        refine ⟨rev', ?_, ?_, ?_⟩
        · simpa using heq
        · exact _root_.le_trans (_root_.le_refl _) hle1
        · exact hle2

/-- General subtraction on `UScalar` succeeds when there is no underflow. -/
theorem sub_uscalar_ok (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, (x - y : Result (UScalar Std.UScalarTy.Usize)) = Result.ok z ∧
      z.val = x.val - y.val := by
  rw [show (x - y : Result (UScalar Std.UScalarTy.Usize))
        = Aeneas.Std.UScalar.sub x y from rfl]
  unfold Aeneas.Std.UScalar.sub
  have hlt : ¬ ((x.val : Nat) < (y.val : Nat)) := by omega
  rw [if_neg hlt]
  refine ⟨_, rfl, ?_⟩
  show (((BitVec.ofNat UScalarTy.Usize.numBits ((x.val - y.val) : Nat))).toNat) = x.val - y.val
  rw [BitVec.toNat_ofNat]
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax x
  have hy : y.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax y
  have hlt2 : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := by omega
  exact Nat.mod_eq_of_lt hlt2

/-- In-bounds `Vec` indexing returns `ok`. -/
theorem vec_index_ok {α : Type u} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      = Result.ok (v[i]) := by
  show v.index_usize i = Result.ok (v[i])
  unfold alloc.vec.Vec.index_usize
  have hv : v[(↑i : Nat)]? = some v[(↑i : Nat)] := by
    exact List.getElem?_eq_getElem h
  rw [hv]
  rfl

/-- One unfolding step of `find_buildings_loop1`. -/
theorem loop1_step (rev_indices : alloc.vec.Vec Std.I64) (result : alloc.vec.Vec Std.I64)
    (m : Std.Usize) (k : Std.Usize) :
    find_buildings_loop1 rev_indices result m k =
      (do let r ← find_buildings_loop1.body rev_indices m result k
          match r with
            | ControlFlow.cont (a, b) =>
                find_buildings_loop1 rev_indices a m b
            | ControlFlow.done x => Result.ok x) := by
  conv_lhs => unfold find_buildings_loop1 loop
  dsimp only [find_buildings_loop1]
  congr 1
  ext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- Addition of one on `UScalar` succeeds (returns `ok`) with the incremented value,
    provided the value is small enough that `k + 1` does not overflow. -/
theorem add_uscalar_one_ok (k : Std.Usize) (hlt : (k : Nat) + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :
    ∃ k1 : Std.Usize, (k + 1#usize : Result (UScalar Std.UScalarTy.Usize)) = Result.ok k1 ∧
      k1.val = k.val + 1 := by
  rw [show (k + 1#usize : Result (UScalar Std.UScalarTy.Usize))
        = Aeneas.Std.UScalar.add k (1#usize) from rfl]
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hone : ((1#usize : UScalar Std.UScalarTy.Usize) : Nat) = 1 := by decide
  have hbnd' : UScalar.check_bounds Std.UScalarTy.Usize ((k : Nat) + ((1#usize : UScalar Std.UScalarTy.Usize) : Nat)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [hone]; simpa using hlt
  refine ⟨Aeneas.Std.UScalar.ofNatCore ((k : Nat) + 1) (by simpa using hlt), ?_, ?_⟩
  · rw [dif_pos hbnd']; rfl
  · exact Aeneas.Std.UScalar.ofNatCore_val_eq _

/-- The body of loop1, computed when `k ≥ m` (termination). -/
theorem body1_neg (rev_indices : alloc.vec.Vec Std.I64) (m : Std.Usize)
    (result : alloc.vec.Vec Std.I64) (k : Std.Usize) (hk : ¬ k < m) :
    find_buildings_loop1.body rev_indices m result k = Result.ok (ControlFlow.done result) := by
  unfold find_buildings_loop1.body
  rw [if_neg hk]

/-- The body of loop1, computed when `k < m`. -/
theorem body1_pos (rev_indices : alloc.vec.Vec Std.I64) (m : Std.Usize)
    (result : alloc.vec.Vec Std.I64) (k : Std.Usize) (hk : k < m) :
    find_buildings_loop1.body rev_indices m result k =
      (do let i ← m - 1#usize
          let i1 ← i - k
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rev_indices i1
          let result1 ← alloc.vec.Vec.push result i2
          let k1 ← k + 1#usize
          Result.ok (ControlFlow.cont (result1, k1))) := by
  unfold find_buildings_loop1.body
  rw [if_pos hk]

/-- The body of loop1, computed when `k < m`, with all binds resolved. -/
theorem body1_pos_reduced (rev_indices : alloc.vec.Vec Std.I64) (m : Std.Usize)
    (result : alloc.vec.Vec Std.I64) (k : Std.Usize) (hk : k < m) (i : Std.Usize)
    (hi : (m - 1#usize : Result (UScalar Std.UScalarTy.Usize)) = Result.ok i)
    (i1 : Std.Usize) (hi1 : (i - k : Result (UScalar Std.UScalarTy.Usize)) = Result.ok i1)
    (i2 : Std.I64)
    (hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) rev_indices i1
        = Result.ok i2)
    (k1 : Std.Usize) (hk1 : (k + 1#usize : Result (UScalar Std.UScalarTy.Usize)) = Result.ok k1)
    (hb : result.length + 1 ≤ Usize.max)
    (hpush : alloc.vec.Vec.push result i2 =
      Result.ok (alloc.vec.Vec.from ((↑result : List Std.I64).concat i2)
        (by rw [List.length_concat]; omega))) :
    find_buildings_loop1.body rev_indices m result k =
      Result.ok (ControlFlow.cont (alloc.vec.Vec.from ((↑result : List Std.I64).concat i2)
        (by rw [List.length_concat]; omega), k1)) := by
  rw [body1_pos rev_indices m result k hk]
  simp only [bind_ok, hi, hi1, hidx, hk1, hpush]

/-- `find_buildings_loop1` terminates and returns `ok`, under the size invariant. -/
theorem loop1_ok (rev_indices : alloc.vec.Vec Std.I64) (rlen : rev_indices.length ≤ 100000) :
    ∀ (d : Nat) (m : Std.Usize) (result : alloc.vec.Vec Std.I64) (k : Std.Usize),
      m.val - k.val = d → k.val ≤ m.val → m.val ≤ rev_indices.length →
      result.length ≤ k.val →
      ∃ res', find_buildings_loop1 rev_indices result m k = Result.ok res' ∧
        result.length ≤ res'.length ∧ res'.length ≤ rev_indices.length := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m result k hdeq hk_bound hlen_bound hres_bound
    rw [loop1_step rev_indices result m k]
    by_cases hkm : k < m
    · -- k.val < m.val
      have hkmv : k.val < m.val := hkm
      have h1 : (1#usize : Std.Usize).val = 1 := by decide
      have hm1 : 1 ≤ m.val := by omega
      -- subtraction m - 1
      obtain ⟨i, hi, hiv⟩ := sub_uscalar_ok m 1#usize (by rw [h1]; omega)
      have hiv' : i.val = m.val - 1 := by rw [hiv, h1]
      -- subtraction i - k
      have hik : k.val ≤ i.val := by rw [hiv']; omega
      obtain ⟨i1, hi1, hi1v⟩ := sub_uscalar_ok i k hik
      have hi1v' : i1.val = i.val - k.val := hi1v
      -- index in bounds
      have hi1len : i1.val < rev_indices.length := by rw [hi1v']; omega
      have hidx := vec_index_ok rev_indices i1 hi1len
      -- push bound
      have hrevlen : result.length + 1 ≤ Usize.max := by
        have := small_le_usize_max (result.length + 1) (by omega)
        exact this
      -- compute the body, resolving all binds to a single `ok`
      have hk1lt : (k : Nat) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        have hbits : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
        have h2 : (2 : Nat) ^ 32 ≤ 2 ^ Std.UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by norm_num) (by
            rw [UScalarTy.Usize_numBits_eq]; exact hbits)
        have hsmall : (100000 : Nat) < 2 ^ 32 := by norm_num
        have hkv : k.val < 100000 := by omega
        show k.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
        omega
      obtain ⟨k1, hk1, hk1v⟩ := add_uscalar_one_ok k hk1lt
      have hpush := push_ok result (rev_indices[i1]) hrevlen
      have hbody := body1_pos_reduced rev_indices m result k hkm i hi i1 hi1
        (rev_indices[i1]) hidx k1 hk1 hrevlen hpush
      rw [hbody]
      -- flatten the outer bind and the match
      simp only [bind_ok]
      -- goal: find_buildings_loop1 rev_indices result1 m k1 = ok res'
      set result1 : alloc.vec.Vec Std.I64 :=
        alloc.vec.Vec.from ((↑result : List Std.I64).concat (rev_indices[i1]))
          (by rw [List.length_concat]; omega) with hresult1def
      have hlt : m.val - k1.val < d := by omega
      have hk1bound : k1.val ≤ m.val := by omega
      have hres1len : result1.length = result.length + 1 := by
        rw [hresult1def]; exact len_push_eq result (rev_indices[i1]) hrevlen
      have hres_bound' : result1.length ≤ k1.val := by
        rw [hres1len, hk1v]; omega
      obtain ⟨res', heq, hle1, hle2⟩ := ih (m.val - k1.val) hlt m result1 k1 rfl hk1bound
        (by omega) hres_bound'
      refine ⟨res', ?_, ?_, ?_⟩
      · exact heq
      · exact _root_.le_trans (by rw [hres1len]; omega) hle1
      · exact hle2
    · -- ¬ k < m : done
      rw [body1_neg rev_indices m result k hkm]
      refine ⟨result, ?_, _root_.le_refl _, ?_⟩
      · simp only [bind_ok]
      · omega

/-- The top-level function `find_buildings` always returns `ok` under the size
    precondition. -/
theorem find_buildings_ok (heights : Aeneas.Std.Slice Std.I64)
    (hlen : heights.val.length ≤ 100000) :
    ∃ r, find_buildings heights = Result.ok r := by
  unfold find_buildings
  by_cases hn : Slice.len heights = 0#usize
  · rw [if_pos hn]
    exact ⟨_, rfl⟩
  · rw [if_neg hn]
    -- loop0
    have hnlen : (Slice.len heights).val = heights.val.length := rfl
    obtain ⟨rev_indices, heq0, hle0, hle0max⟩ :=
      loop0_ok heights hlen (Slice.len heights).val
        (alloc.vec.Vec.new Std.I64) (-1)#i64 (Slice.len heights) rfl
        (by simp [hnlen])
    -- length bound on rev_indices
    have hrlen : rev_indices.length ≤ 100000 := by
      have : rev_indices.length ≤ heights.val.length := hle0max
      omega
    -- set m
    set m : Std.Usize := alloc.vec.Vec.len rev_indices with hmdef
    have hmval : m.val = rev_indices.length := rfl
    -- loop1
    obtain ⟨res', heq1, _, _⟩ :=
      loop1_ok rev_indices hrlen m.val m
        (alloc.vec.Vec.new Std.I64) 0#usize rfl (by simp) (_root_.le_of_eq hmval) (by simp)
    -- collapse the bind over loop0's result
    rw [heq0]
    simp only [bind_ok]
    exact ⟨res', heq1⟩

end Aegis.FindBuildings.Spec

end -- Aegis.FindBuildingsSpec

/-!
# Specifications of `Aegis.FindBuildings.find_buildings`

LeetCode problem `buildings-with-an-ocean-view`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.FindBuildings

  def elem (l : List Std.I64) (i : Nat) : Int :=
    match l[i]? with
    | some x => x.val
    | none => 0

  def elemNat (l : List Std.I64) (k : Nat) : Nat :=
    (elem l k).toNat

  @[reducible]
  def OceanView (l : List Std.I64) (i : Nat) : Prop :=
    i < l.length ∧ ∀ j ∈ List.range l.length, i < j → elem l j < elem l i

  def oceanViewCount (l : List Std.I64) : Nat :=
    ((List.range l.length).filter (fun i => decide (OceanView l i))).length

  /-- Define an index i to have an ocean view when 0 <= i < len(heights) and for every j with i < j < len(heights), heights[j] < heights[i]. Under the preconditions, the function returns a result r (it does not fail), and r is exactly the list of all indices that have an ocean view, in increasing order. Equivalently: for every k with 0 <= k < len(r), r[k] has an ocean view; for every i that has an ocean view there is exactly one k with 0 <= k < len(r) and r[k] = i; and for every k with 0 <= k < len(r) - 1, r[k] < r[k + 1].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_1
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∃ r, Aegis.FindBuildings.find_buildings heights = ok r ∧
        (∀ k, k < r.val.length → OceanView heights.val (elemNat r.val k)) ∧
        (∀ i, OceanView heights.val i →
          ∃! k, k < r.val.length ∧ elem r.val k = (i : Int)) ∧
        (∀ k, k + 1 < r.val.length → elem r.val k < elem r.val (k + 1)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∃ r, Aegis.FindBuildings.find_buildings heights = ok r ∧
          (∀ k, k < r.val.length → OceanView heights.val (elemNat r.val k)) ∧
          (∀ i, OceanView heights.val i →
            ∃! k, k < r.val.length ∧ elem r.val k = (i : Int)) ∧
          (∀ k, k + 1 < r.val.length → elem r.val k < elem r.val (k + 1))) := by
    sorry

  /-- Under the preconditions, find_buildings returns successfully: there exists a vector r such that the result is r. It does not fail with overflow, out-of-bounds, or panic.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_2
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∃ r, Aegis.FindBuildings.find_buildings heights = ok r :=
  Aegis.FindBuildings.Spec.find_buildings_ok heights hlen2

  theorem spec_2_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∃ r, Aegis.FindBuildings.find_buildings heights = ok r) := by
    sorry

  /-- Whenever find_buildings returns a result r, for every k with 0 <= k < len(r), 0 <= r[k] < len(heights).
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_3
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∀ k, k < r.val.length →
          0 ≤ elem r.val k ∧ elem r.val k < (heights.val.length : Int) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∀ k, k < r.val.length →
            0 ≤ elem r.val k ∧ elem r.val k < (heights.val.length : Int)) := by
    sorry

  /-- Whenever find_buildings returns a result r, for every k with 0 <= k < len(r) - 1, r[k] < r[k + 1].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_4
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∀ k, k + 1 < r.val.length → elem r.val k < elem r.val (k + 1) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∀ k, k + 1 < r.val.length → elem r.val k < elem r.val (k + 1)) := by
    sorry

  /-- Whenever find_buildings returns a result r, len(r) >= 1.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_5
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r → 1 ≤ r.val.length := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r → 1 ≤ r.val.length) := by
    sorry

  /-- Whenever find_buildings returns a result r, there exists k with 0 <= k < len(r) and r[k] = len(heights) - 1.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_6
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∃ k, k < r.val.length ∧ elem r.val k = (heights.val.length : Int) - 1 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∃ k, k < r.val.length ∧ elem r.val k = (heights.val.length : Int) - 1) := by
    sorry

  /-- Whenever find_buildings returns a result r, len(r) >= 1 and r[len(r) - 1] = len(heights) - 1.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_7
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        1 ≤ r.val.length ∧
          elem r.val (r.val.length - 1) = (heights.val.length : Int) - 1 := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          1 ≤ r.val.length ∧
            elem r.val (r.val.length - 1) = (heights.val.length : Int) - 1) := by
    sorry

  /-- If all heights are equal, that is for every i with 0 <= i < len(heights), heights[i] = heights[0], then whenever find_buildings returns a result r, len(r) = 1 and r[0] = len(heights) - 1.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_8
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
      (heq : ∀ i, i < heights.val.length → elem heights.val i = elem heights.val 0) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        r.val.length = 1 ∧ elem r.val 0 = (heights.val.length : Int) - 1 := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
        (heq : ∀ i, i < heights.val.length → elem heights.val i = elem heights.val 0), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          r.val.length = 1 ∧ elem r.val 0 = (heights.val.length : Int) - 1) := by
    sorry

  /-- If for every i with 0 <= i < len(heights) - 1, heights[i] > heights[i + 1], then whenever find_buildings returns a result r, len(r) = len(heights) and for every k with 0 <= k < len(r), r[k] = k.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_9
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
      (hdec : ∀ i, i + 1 < heights.val.length →
        elem heights.val (i + 1) < elem heights.val i) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        r.val.length = heights.val.length ∧
          ∀ k, k < r.val.length → elem r.val k = (k : Int) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
        (hdec : ∀ i, i + 1 < heights.val.length →
          elem heights.val (i + 1) < elem heights.val i), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          r.val.length = heights.val.length ∧
            ∀ k, k < r.val.length → elem r.val k = (k : Int)) := by
    sorry

  /-- If for every i with 0 <= i < len(heights) - 1, heights[i] < heights[i + 1], then whenever find_buildings returns a result r, len(r) = 1 and r[0] = len(heights) - 1.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_10
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
      (hinc : ∀ i, i + 1 < heights.val.length →
        elem heights.val i < elem heights.val (i + 1)) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        r.val.length = 1 ∧ elem r.val 0 = (heights.val.length : Int) - 1 := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
        (hinc : ∀ i, i + 1 < heights.val.length →
          elem heights.val i < elem heights.val (i + 1)), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          r.val.length = 1 ∧ elem r.val 0 = (heights.val.length : Int) - 1) := by
    sorry

  /-- Whenever find_buildings returns a result r, for every index i with 0 <= i < len(heights) that does not occur in r (that is, r[k] != i for all k with 0 <= k < len(r)), there exists j with i < j < len(heights) and heights[j] >= heights[i].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_11
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∀ i, i < heights.val.length →
          (∀ k, k < r.val.length → elem r.val k ≠ (i : Int)) →
            ∃ j, i < j ∧ j < heights.val.length ∧
              elem heights.val i ≤ elem heights.val j := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∀ i, i < heights.val.length →
            (∀ k, k < r.val.length → elem r.val k ≠ (i : Int)) →
              ∃ j, i < j ∧ j < heights.val.length ∧
                elem heights.val i ≤ elem heights.val j) := by
    sorry

  /-- Whenever find_buildings returns a result r, for every k with 0 <= k < len(r) and every j with r[k] < j < len(heights), heights[j] < heights[r[k]].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_12
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∀ k, k < r.val.length →
          ∀ j, elemNat r.val k < j → j < heights.val.length →
            elem heights.val j < elem heights.val (elemNat r.val k) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∀ k, k < r.val.length →
            ∀ j, elemNat r.val k < j → j < heights.val.length →
              elem heights.val j < elem heights.val (elemNat r.val k)) := by
    sorry

  /-- Whenever find_buildings returns a result r, for every k with 0 <= k < len(r) - 1, heights[r[k]] > heights[r[k + 1]].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_13
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        ∀ k, k + 1 < r.val.length →
          elem heights.val (elemNat r.val (k + 1)) <
            elem heights.val (elemNat r.val k) := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          ∀ k, k + 1 < r.val.length →
            elem heights.val (elemNat r.val (k + 1)) <
              elem heights.val (elemNat r.val k)) := by
    sorry

  /-- Whenever find_buildings returns a result r, len(r) equals the number of indices i with 0 <= i < len(heights) and for every j with i < j < len(heights), heights[j] < heights[i].
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_14
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        r.val.length = oceanViewCount heights.val := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          r.val.length = oceanViewCount heights.val) := by
    sorry

  /-- Whenever find_buildings returns a result r, len(r) >= 1, the index r[0] has an ocean view (for every j with r[0] < j < len(heights), heights[j] < heights[r[0]]), and no index i with 0 <= i < r[0] has an ocean view (that is, for every such i there exists j with i < j < len(heights) and heights[j] >= heights[i]).
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_15
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000) :
      ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
        1 ≤ r.val.length ∧
          OceanView heights.val (elemNat r.val 0) ∧
          ∀ i, i < elemNat r.val 0 →
            ∃ j, i < j ∧ j < heights.val.length ∧
              elem heights.val i ≤ elem heights.val j := by
    sorry

  theorem spec_15_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000), ∀ r, Aegis.FindBuildings.find_buildings heights = ok r →
          1 ≤ r.val.length ∧
            OceanView heights.val (elemNat r.val 0) ∧
            ∀ i, i < elemNat r.val 0 →
              ∃ j, i < j ∧ j < heights.val.length ∧
                elem heights.val i ≤ elem heights.val j) := by
    sorry

  /-- For any slice h' of the same length as heights that also satisfies the problem constraints, and any integer C such that h'[i] = heights[i] + C for every i, whenever find_buildings(heights) returns r and find_buildings(h') returns r', the sequences r and r' are equal.
    Preconditions: len(heights) >= 1, len(heights) <= 100000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
  theorem spec_16
      (heights : Slice Std.I64)
      (hlen1 : 1 ≤ heights.val.length)
      (hlen2 : heights.val.length ≤ 100000)
      (hval : ∀ i, i < heights.val.length →
        1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
      (h' : Slice Std.I64) (C : Int)
      (hlen' : h'.val.length = heights.val.length)
      (hlen1' : 1 ≤ h'.val.length)
      (hlen2' : h'.val.length ≤ 100000)
      (hval' : ∀ i, i < h'.val.length →
        1 ≤ elem h'.val i ∧ elem h'.val i ≤ 1000000000)
      (hshift : ∀ i, i < heights.val.length →
        elem h'.val i = elem heights.val i + C) :
      ∀ r r', Aegis.FindBuildings.find_buildings heights = ok r →
        Aegis.FindBuildings.find_buildings h' = ok r' → r.val = r'.val := by
    sorry

  theorem spec_16_neg :
      ¬ (∀ (heights : Slice Std.I64)
        (hlen1 : 1 ≤ heights.val.length)
        (hlen2 : heights.val.length ≤ 100000)
        (hval : ∀ i, i < heights.val.length →
          1 ≤ elem heights.val i ∧ elem heights.val i ≤ 1000000000)
        (h' : Slice Std.I64) (C : Int)
        (hlen' : h'.val.length = heights.val.length)
        (hlen1' : 1 ≤ h'.val.length)
        (hlen2' : h'.val.length ≤ 100000)
        (hval' : ∀ i, i < h'.val.length →
          1 ≤ elem h'.val i ∧ elem h'.val i ≤ 1000000000)
        (hshift : ∀ i, i < heights.val.length →
          elem h'.val i = elem heights.val i + C), ∀ r r', Aegis.FindBuildings.find_buildings heights = ok r →
          Aegis.FindBuildings.find_buildings h' = ok r' → r.val = r'.val) := by
    sorry

  end AegisSpec.FindBuildings
