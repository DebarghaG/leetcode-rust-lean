import Aegis.FindBuildings.Code.Funs

/-
Proof of `spec_16` (buildings-with-an-ocean-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindBuildings.Congr

/-!
# Congruence lemmas for `find_buildings`

We prove that `find_buildings` only depends on the comparison structure of the
heights slice.  In particular, translating every height by a constant `C`
preserves the result, since all comparisons are preserved.
-/

open Aeneas Aeneas.Std Result

/-- Injectivity of the coinductive `ITree.ret` constructor. -/
theorem tree_ret_inj {E : Data.Coinductive.Effect} {α : Type u} (a b : α)
    (h : (Data.Coinductive.ITree.ret a : Data.Coinductive.ITree E α)
        = Data.Coinductive.ITree.ret b) : a = b := by
  have h2 := congrArg (fun c => c.approx 1) h
  -- reduce `approx 1` to the packed PF node at index `In.ret a` / `In.ret b`
  injection h2 with h4

namespace Aegis.FindBuildings

/-- Value of `i - 1` as a `Result Usize` when `i ≥ 1`: it succeeds with value
`i.val - 1`. -/
theorem usize_sub_one_eq (i : Usize) (h : 1 ≤ i.val) :
    ((i - 1#usize : Result Usize) >>= (fun a => ok a.val)) = ok (i.val - 1) := by
  show UScalar.sub i (1#usize) >>= _ = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by show ¬ i.val < 1; omega), bind_tc_ok]
  congr 1
  show (UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits (i.val - (1#usize : Usize).val))).val
      = i.val - 1
  show (BitVec.ofNat UScalarTy.Usize.numBits (i.val - (1#usize : Usize).val)).toNat = i.val - 1
  rw [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.sub_lt (by omega) (by norm_num)) (UScalar.hmax i))]
  norm_num

/-- The raw value of `i - 1#usize` as a `Result Usize` when `i ≥ 1`. -/
theorem usize_sub_one_ok (i : Usize) (h : 1 ≤ i.val) :
    (i - 1#usize : Result Usize) =
      ok (UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1))) := by
  show UScalar.sub i (1#usize) = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by show ¬ i.val < 1; omega)]
  congr 1

/-- Value of the UScalar produced by `i - 1#usize` when `i ≥ 1`. -/
theorem usize_sub_one_val (i : Usize) (h : 1 ≤ i.val) :
    (UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1))).val = i.val - 1 := by
  show (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1)).toNat = i.val - 1
  rw [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (lt_trans (Nat.sub_lt (by omega) (by norm_num)) (UScalar.hmax i))]

/-- Value of `Slice.index_usize` for an in-bounds index. -/
theorem index_usize_eq_ok (s : Slice Std.I64) (i1 : Usize)
    (h : i1.val < s.val.length) :
    Slice.index_usize s i1 = ok (s.val[i1]) := by
  unfold Slice.index_usize
  have key : s.val[i1]? = some (s.val[i1]) := by
    rw [show s.val[i1]? = s.val[i1.val]? from rfl]
    exact List.getElem?_eq_getElem ..
  rw [show s[i1]? = s.val[i1]? from rfl, key]

/-- Unfolding equation for an Aeneas `loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      body x >>= (fun r => match r with
        | ControlFlow.cont a => loop body a
        | ControlFlow.done a => ok a) := by
  rw [Aeneas.Std.loop]
  rfl

/-- The loop0 body, when `i ≤ 0`, terminates with `done`. -/
theorem loop0_body_done (s : Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (mr : Std.I64) (i : Usize) (hne : ¬ i > 0#usize) :
    find_buildings_loop0.body s rev mr i = ok (ControlFlow.done rev) := by
  simp only [find_buildings_loop0.body, if_neg hne]

/-- Relation on the two `max_right` values that is invariant through loop0. -/
def MRrel (C : Int) (mr1 mr2 : Std.I64) : Prop :=
  (mr2.val : Int) = mr1.val + C ∨ (mr1.val = -1 ∧ mr2.val = -1)

/-- One iteration of `find_buildings_loop0` at a positive index with a strictly
    larger height: it pushes the lifted index and continues at `i - 1`. -/
theorem loop0_step_push (s : Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (mr : Std.I64) (i : Usize) (hi0 : i > 0#usize)
    (i1 : Usize) (hi1 : i1.val = i.val - 1) (hlt : i1.val < s.val.length)
    (hi1dec : (i - 1#usize : Result Usize) = ok i1)
    (h : Std.I64) (hh : h = s.val[i1]'hlt) (hgt : h > mr) :
    find_buildings_loop0 s rev mr i =
      rev.push (UScalar.hcast IScalarTy.I64 i1)
        >>= fun rev1 => find_buildings_loop0 s rev1 h i1 := by
  rw [find_buildings_loop0, loop_unfold]
  simp only [find_buildings_loop0.body]
  rw [if_pos hi0, hi1dec]
  simp only [bind_ok, index_usize_eq_ok s i1 hlt]
  rw [hh] at hgt
  rw [if_pos hgt]
  -- reduce the two outer binds (lift, push) keeping the body intact
  have hlift : (lift (UScalar.hcast IScalarTy.I64 i1) : Result Std.I64)
      = ok (UScalar.hcast IScalarTy.I64 i1) := rfl
  simp only [hlift, bind_ok]
  refine (bind_assoc _ _ _).trans ?_
  apply bind_congr
  intro rev1
  rw [bind_tc_ok]
  rw [← hh]
  dsimp only [find_buildings_loop0]
  congr 1

/-- One iteration of `find_buildings_loop0` at a positive index with a height
    not strictly larger than `max_right`: it continues at `i - 1` without
    pushing. -/
theorem loop0_step_nopush (s : Slice Std.I64) (rev : alloc.vec.Vec Std.I64)
    (mr : Std.I64) (i : Usize) (hi0 : i > 0#usize)
    (i1 : Usize) (hi1 : i1.val = i.val - 1) (hlt : i1.val < s.val.length)
    (hi1dec : (i - 1#usize : Result Usize) = ok i1)
    (h : Std.I64) (hh : h = s.val[i1]'hlt) (hgt : ¬ h > mr) :
    find_buildings_loop0 s rev mr i = find_buildings_loop0 s rev mr i1 := by
  rw [find_buildings_loop0, loop_unfold]
  simp only [find_buildings_loop0.body]
  rw [if_pos hi0, hi1dec]
  simp only [bind_ok, index_usize_eq_ok s i1 hlt]
  rw [hh] at hgt
  rw [if_neg hgt]
  rw [bind_tc_ok]
  dsimp only [find_buildings_loop0]
  congr 1

theorem loop0_congr (s1 s2 : Slice Std.I64) (C : Int)
    (hlen : s2.val.length = s1.val.length)
    (hlo1 : ∀ (j : Usize) (hj : j.val < s1.val.length), 1 ≤ (s1.val[j]'hj).val)
    (hlo2 : ∀ (j : Usize) (hj : j.val < s2.val.length), 1 ≤ (s2.val[j]'hj).val)
    (hval : ∀ (j : Usize) (hj : j.val < s1.val.length) (hj2 : j.val < s2.val.length),
      ((s2.val[j]'hj2).val : Int) = (s1.val[j]'hj).val + C) :
    ∀ (n : Nat) (i : Usize) (hi : i.val ≤ s1.val.length) (hn : i.val = n)
      (rev : alloc.vec.Vec Std.I64) (mr1 mr2 : Std.I64),
      MRrel C mr1 mr2 →
      find_buildings_loop0 s1 rev mr1 i = find_buildings_loop0 s2 rev mr2 i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro i hi hn rev mr1 mr2 hmr
    by_cases hi0 : i > 0#usize
    · -- i > 0, do one iteration
      have hi0val : 1 ≤ i.val := by
        have hpos : (0#usize : Usize).val < i.val := hi0
        have hz : (0#usize : Usize).val = 0 := rfl
        omega
      -- the index being read this step
      set i1 : Usize := UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1)) with hi1def
      have hi1val : i1.val = i.val - 1 := usize_sub_one_val i hi0val
      have hi1lt1 : i1.val < s1.val.length := by
        rw [hi1val]; omega
      have hi1lt2 : i1.val < s2.val.length := by
        rw [hi1val]; omega
      -- the values
      have hv1 : 1 ≤ (s1.val[i1]'hi1lt1).val := hlo1 i1 hi1lt1
      have hv2 : 1 ≤ (s2.val[i1]'hi1lt2).val := hlo2 i1 hi1lt2
      have hvval : ((s2.val[i1]'hi1lt2).val : Int) = (s1.val[i1]'hi1lt1).val + C :=
        hval i1 hi1lt1 hi1lt2
      -- comparison agreement, on the value level
      have hcmpval : ((s2.val[i1]'hi1lt2).val > mr2.val) ↔ ((s1.val[i1]'hi1lt1).val > mr1.val) := by
        rcases hmr with hmr | hmr
        · -- mr2 = mr1 + C
          rw [hvval, hmr]
          constructor <;> intro hc <;> omega
        · -- both -1
          rw [hmr.1, hmr.2, hvval]
          constructor <;> intro hc <;> omega
      have hcmp : ((s2.val[i1]'hi1lt2) > mr2) ↔ ((s1.val[i1]'hi1lt1) > mr1) := by
        rw [gt_iff_lt, gt_iff_lt,
            show (mr2 < (s2.val[i1]'hi1lt2)) ↔ (mr2.val < (s2.val[i1]'hi1lt2).val)
              from IScalar.lt_equiv mr2 (s2.val[i1]'hi1lt2),
            show (mr1 < (s1.val[i1]'hi1lt1)) ↔ (mr1.val < (s1.val[i1]'hi1lt1).val)
              from IScalar.lt_equiv mr1 (s1.val[i1]'hi1lt1)]
        exact hcmpval
      by_cases hcase : (s1.val[i1]'hi1lt1) > mr1
      · -- push case
        have hc2 : (s2.val[i1]'hi1lt2) > mr2 := hcmp.mpr hcase
        rw [loop0_step_push s1 rev mr1 i hi0 i1 hi1val hi1lt1
              (usize_sub_one_ok i hi0val) (s1.val[i1]'hi1lt1) rfl hcase,
            loop0_step_push s2 rev mr2 i hi0 i1 hi1val hi1lt2
              (usize_sub_one_ok i hi0val) (s2.val[i1]'hi1lt2) rfl hc2]
        apply bind_congr
        intro rev1
        exact IH (i1.val) (by omega) i1 (by omega) rfl rev1
          (s1.val[i1]'hi1lt1) (s2.val[i1]'hi1lt2) (by left; exact hvval)
      · -- no-push case
        have hc2 : ¬ (s2.val[i1]'hi1lt2) > mr2 := fun h => hcase (hcmp.mp h)
        rw [loop0_step_nopush s1 rev mr1 i hi0 i1 hi1val hi1lt1
              (usize_sub_one_ok i hi0val) (s1.val[i1]'hi1lt1) rfl hcase,
            loop0_step_nopush s2 rev mr2 i hi0 i1 hi1val hi1lt2
              (usize_sub_one_ok i hi0val) (s2.val[i1]'hi1lt2) rfl hc2]
        exact IH (i1.val) (by omega) i1 (by omega) rfl rev mr1 mr2 hmr
    · -- i = 0, terminate
      have hne : ¬ i > 0#usize := hi0
      have key1 : find_buildings_loop0 s1 rev mr1 i = ok rev := by
        rw [find_buildings_loop0, loop_unfold]
        simp only [find_buildings_loop0.body, if_neg hne, bind_tc_ok]
      have key2 : find_buildings_loop0 s2 rev mr2 i = ok rev := by
        rw [find_buildings_loop0, loop_unfold]
        simp only [find_buildings_loop0.body, if_neg hne, bind_tc_ok]
      rw [key1, key2]

/-- `find_buildings_loop1` only depends on the `rev_indices` it reads. -/
theorem loop1_congr (rev1 rev2 : alloc.vec.Vec Std.I64)
    (hrev : rev1 = rev2) (res : alloc.vec.Vec Std.I64) (m k : Usize) :
    find_buildings_loop1 rev1 res m k = find_buildings_loop1 rev2 res m k := by
  subst hrev
  rfl

/-- Congruence of `find_buildings` on slices with equal length and values that
    agree up to a constant shift: the results are equal. -/
theorem find_buildings_congr (s1 s2 : Slice Std.I64) (C : Int)
    (hlen : s2.val.length = s1.val.length)
    (hlo1 : ∀ (j : Usize) (hj : j.val < s1.val.length), 1 ≤ (s1.val[j]'hj).val)
    (hlo2 : ∀ (j : Usize) (hj : j.val < s2.val.length), 1 ≤ (s2.val[j]'hj).val)
    (hval : ∀ (j : Usize) (hj : j.val < s1.val.length) (hj2 : j.val < s2.val.length),
      ((s2.val[j]'hj2).val : Int) = (s1.val[j]'hj).val + C) :
    find_buildings s1 = find_buildings s2 := by
  unfold find_buildings
  have hlen1 : Slice.len s1 = s1.val.length := rfl
  have hlen2 : Slice.len s2 = s2.val.length := rfl
  have hleneq : Slice.len s2 = Slice.len s1 := by
    apply UScalar.val_eq_imp_iff.mpr
    show s2.val.length = s1.val.length
    exact hlen
  by_cases hn0 : Slice.len s1 = 0#usize
  · have hn1 : Slice.len s2 = 0#usize := hleneq.trans hn0
    rw [if_pos hn0, if_pos hn1]
  · have hn1 : Slice.len s2 ≠ 0#usize := fun h => hn0 (hleneq ▸ h)
    rw [if_neg hn0, if_neg hn1]
    -- the loop0 results are equal
    have hloop0 : find_buildings_loop0 s1 (alloc.vec.Vec.new Std.I64) (-1)#i64
        (Slice.len s1) = find_buildings_loop0 s2 (alloc.vec.Vec.new Std.I64) (-1)#i64
        (Slice.len s2) := by
      rw [hleneq]
      exact loop0_congr s1 s2 C hlen hlo1 hlo2 hval (Slice.len s1)
        (Slice.len s1) (le_refl _) rfl (alloc.vec.Vec.new Std.I64) (-1)#i64 (-1)#i64
        (by right; exact ⟨by decide, by decide⟩)
    rw [hloop0]

/-- Injectivity of the `ok` constructor of the (coinductive) Aeneas `Result`. -/
theorem result_ok_inj {α : Type*}
    (a b : α)
    (h : (ok a : Aeneas.Std.Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result.ok Aeneas.Std.Result at h
  have h2 := congrArg
    (fun (c : Data.Coinductive.ITree RustEffect α) => c.approx 1) h
  injection h2 with h4

end Aegis.FindBuildings

end -- Aegis.FindBuildings.Congr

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
      ∃ r, Aegis.FindBuildings.find_buildings heights = ok r := by
    sorry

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
    -- relate `elem` at an in-bounds Usize index to `.val`
    have helem : ∀ (l : List Std.I64) (j : Usize) (hj : j.val < l.length),
        elem l j.val = (l[j]'hj).val := by
      intro l j hj
      unfold elem
      rw [show l[j.val]? = some (l[j.val]) from List.getElem?_eq_getElem hj]
      rfl
    -- lower-bound hypotheses in terms of `.val`
    have hlo1 : ∀ (j : Usize) (hj : j.val < heights.val.length),
        1 ≤ (heights.val[j]'hj).val := by
      intro j hj
      have := (hval j.val hj).1
      rwa [helem heights.val j hj] at this
    have hlo2 : ∀ (j : Usize) (hj : j.val < h'.val.length),
        1 ≤ (h'.val[j]'hj).val := by
      intro j hj
      have := (hval' j.val hj).1
      rwa [helem h'.val j hj] at this
    -- value-shift hypothesis in terms of `.val`
    have hvalarg : ∀ (j : Usize) (hj : j.val < heights.val.length)
        (hj2 : j.val < h'.val.length),
        ((h'.val[j]'hj2).val : Int) = (heights.val[j]'hj).val + C := by
      intro j hj hj2
      have := hshift j.val hj
      rw [helem h'.val j hj2, helem heights.val j hj] at this
      exact_mod_cast this
    have key : Aegis.FindBuildings.find_buildings heights
        = Aegis.FindBuildings.find_buildings h' :=
      Aegis.FindBuildings.find_buildings_congr heights h' C hlen' hlo1 hlo2 hvalarg
    intro r r' hr hr'
    rw [key] at hr
    have hrr : ok r = ok r' := hr.symm.trans hr'
    have hreq : r = r' := Aegis.FindBuildings.result_ok_inj r r' hrr
    exact congrArg (fun x => x.val) hreq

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
