import Aegis.FindBuildings.Code.Funs

/-
Proof of `spec_8` (buildings-with-an-ocean-view).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindBuildingsSpec

open Aeneas Aeneas.Std Result

namespace Dev.FindBuildingsSpec

/-- One-step unfolding of loop0. -/
theorem loop0_unfold (heights : Slice Std.I64) (rev_indices : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) :
    Aegis.FindBuildings.find_buildings_loop0 heights rev_indices max_right i =
      ((Aegis.FindBuildings.find_buildings_loop0.body heights rev_indices max_right i) >>=
        fun r => match r with
          | .cont x =>
              Aegis.FindBuildings.find_buildings_loop0 heights x.1 x.2.1 x.2.2
          | .done x => ok x) := by
  conv_lhs => rw [Aegis.FindBuildings.find_buildings_loop0.eq_def]
  show Aeneas.Std.loop _ _ = _
  unfold Aeneas.Std.loop
  dsimp only []
  congr 1
  funext r
  match r with
  | .cont x =>
      show Aeneas.Std.loop _ x = _
      rfl
  | .done x => rfl

/-- Body reduction. -/
theorem loop0_body (heights : Slice Std.I64) (rev_indices : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (i : Std.Usize) :
    Aegis.FindBuildings.find_buildings_loop0.body heights rev_indices max_right i =
      (if i > 0#usize then do
          let i1 ← i - 1#usize
          let h ← heights.index_usize i1
          if h > max_right then do
              let i2 ← lift (UScalar.hcast .I64 i1)
              let rev_indices1 ← rev_indices.push i2
              ok (ControlFlow.cont (rev_indices1, h, i1))
            else ok (ControlFlow.cont (rev_indices, max_right, i1))
        else ok (ControlFlow.done rev_indices)) := by
  rw [Aegis.FindBuildings.find_buildings_loop0.body.eq_def]

/-- Value of the `hcast` coercion, for indices small enough to fit in 63 bits. -/
theorem hcast_value (i1 : Std.Usize) (h : i1.val < 2^63) :
    (UScalar.hcast IScalarTy.I64 i1).val = (i1.val : ℤ) := by
  show (BitVec.zeroExtend 64 i1.bv).toInt = (i1.val : ℤ)
  rw [BitVec.zeroExtend_eq_setWidth]
  have hle : UScalarTy.Usize.numBits ≤ 64 := System.Platform.numBits_le
  have htn : (BitVec.setWidth 64 i1.bv).toNat = i1.val := by
    rw [BitVec.toNat_setWidth_of_le hle]; rfl
  rw [show (BitVec.setWidth 64 i1.bv).toInt = (BitVec.setWidth 64 i1.bv).toNat from
    BitVec.toInt_eq_toNat_of_lt (by rw [htn]; have := UScalar.hmax i1; omega)]
  rw [htn]

/-- Subtraction in the Usize Result monad, when `1 ≤ n`. -/
theorem usub_one (n : Std.Usize) (hn : 1 ≤ n.val) :
    (n - 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar) := by
  show n.sub (1#usize) = _
  unfold Aeneas.Std.UScalar.sub
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  rw [if_neg]
  · rfl
  · rw [h1]; omega

/-- Index reduction for `index_usize` on a valid index. -/
theorem index_usize_value (heights : Slice Std.I64) (j : Std.Usize)
    (hj : j.val < heights.val.length) :
    heights.index_usize j = ok (heights.val[j.val]!) := by
  unfold Aeneas.Std.Slice.index_usize
  have hkey : heights[j]? = some (heights.val[j.val]!) := by
    have e1 : heights[j]? = (↑heights)[j.val]? := rfl
    rw [e1]
    simp [List.getElem?_eq_getElem hj]
  split
  · rename_i hnone
    rw [hnone] at hkey
    exact absurd hkey (by simp)
  · rename_i x hx
    have hxv : x = heights.val[j.val]! := by
      have := hx.symm.trans hkey
      exact (Option.some.injEq _ _).mp this
    rw [hxv]

/-- `U32.max` as an explicit numeral. -/
theorem u32_max_eq : (U32.max : ℕ) = 2 ^ 32 - 1 := by
  simp [U32.max, U32.numBits]

/-- Pushing onto an empty vector succeeds and yields a length-one vector. -/
theorem push_new_eq (x : Std.I64) :
    ∃ w : alloc.vec.Vec Std.I64,
      (alloc.vec.Vec.new Std.I64).push x = ok w ∧ w.length = 1 ∧ w[0]! = x := by
  refine ⟨alloc.vec.Vec.from ([x] : List Std.I64) (by
    simp only [List.length_cons, List.length_nil]
    rw [Aeneas.Std.Usize.max_def, Usize.numBits_eq]
    have hpos := System.Platform.numBits_pos
    have h2 : 2 ≤ 2 ^ System.Platform.numBits := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) hpos
    omega), ?_, ?_, ?_⟩
  · unfold Aeneas.Std.alloc.vec.Vec.push Aeneas.Std.alloc.vec.Vec.new
    norm_num [Array.length]
    exact dif_pos (Or.inl (by rw [u32_max_eq]; omega))
  · rfl
  · rfl

/-- No-push iteration: if every index below `i` has height `≤ max_right`, then loop0
    starting from `i` simply terminates with `rev_indices` unchanged. -/
theorem loop0_no_push (heights : Slice Std.I64) (rev_indices : alloc.vec.Vec Std.I64)
    (max_right : Std.I64) (n : Std.Usize) :
    ∀ k : ℕ, ∀ i : Std.Usize, i.val = k → i.val ≤ n.val → n.val = heights.val.length →
      (∀ j, j < i.val → heights.val[j]! ≤ max_right) →
      Aegis.FindBuildings.find_buildings_loop0 heights rev_indices max_right i =
        ok rev_indices := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro i hi hkn hn hge
    have hmaxn : n.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax n
    rw [loop0_unfold, loop0_body]
    by_cases hk : i = 0#usize
    · -- i = 0, body returns done
      subst hk
      simp only [gt_iff_lt, lt_irrefl, if_false]
      show (ok (ControlFlow.done rev_indices) >>= _) = _
      rw [bind_tc_ok]
    · -- i > 0
      have hpos : i > 0#usize := by
        exact lt_of_le_of_ne (Nat.zero_le _) (fun h => hk h.symm)
      have hi_pos : 1 ≤ i.val := by
        have : 0 < i.val := gt_iff_lt.mpr hpos
        omega
      rw [if_pos hpos]
      -- the inner do-block reduces to a single cont (no push)
      set i1 : Std.Usize := BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1) #uscalar with hi1def
      have hi1val : i1.val = i.val - 1 := by
        rw [hi1def]; show (BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1) #uscalar).val = i.val - 1
        exact Nat.mod_eq_of_lt (by omega)
      have hival : i1.val < heights.val.length := by rw [hi1val]; omega
      have hnlen : n.val = heights.val.length := hn
      have hsub : (i - 1#usize : Result (UScalar UScalarTy.Usize)) =
          ok i1 := by
        show i.sub (1#usize) = _
        unfold Aeneas.Std.UScalar.sub
        have h1 : (1#usize : Std.Usize).val = 1 := rfl
        rw [if_neg]
        · rfl
        · rw [h1]; omega
      have hle : heights.val[i1.val]! ≤ max_right := hge i1.val (by omega)
      have hblock :
          (do let i1' ← i - 1#usize
              let h' ← heights.index_usize i1'
              if h' > max_right then do
                  let i2' ← lift (UScalar.hcast .I64 i1')
                  let rev_indices1' ← rev_indices.push i2'
                  ok (ControlFlow.cont (rev_indices1', h', i1'))
                else ok (ControlFlow.cont (rev_indices, max_right, i1'))) =
          (ok (ControlFlow.cont (rev_indices, max_right, i1)) :
            Result (ControlFlow ((alloc.vec.Vec Std.I64) × Std.I64 × Std.Usize)
              (alloc.vec.Vec Std.I64))) := by
        rw [hsub, bind_ok, index_usize_value heights i1 hival, bind_ok]
        exact if_neg (not_lt.mpr hle)
      rw [hblock, bind_tc_ok]
      -- apply IH at i1
      exact IH (i1.val) (by omega) i1 rfl (by omega) hnlen
        (fun j hj => hge j (by rw [hi1val] at hj; omega))

/-- loop0 on the equal-heights case produces a single index `n-1`. -/
theorem loop0_value (heights : Slice Std.I64) (n : Std.Usize) (hn : 1 ≤ n.val)
    (hlen : n.val = heights.val.length)
    (hval : ∀ i, i < heights.val.length →
      (1 : Int) ≤ (heights.val[i]!).val ∧ (heights.val[i]!).val ≤ 1000000000)
    (heq : ∀ i, i < heights.val.length →
      (heights.val[i]!).val = (heights.val[0]!).val) :
    ∃ v : alloc.vec.Vec Std.I64,
      Aegis.FindBuildings.find_buildings_loop0 heights (alloc.vec.Vec.new Std.I64) (-1)#i64 n =
        ok v ∧ v.length = 1 ∧ v[0]! = (UScalar.hcast IScalarTy.I64
          (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar)) := by
  rw [loop0_unfold, loop0_body]
  have hn_pos : n > 0#usize := by
    rw [gt_iff_lt]
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    have hne : n.val ≠ 0 := by omega
    exact lt_of_le_of_ne (Nat.zero_le _) (fun h => hne (by rw [← h, h0]))
  rw [if_pos hn_pos]
  -- subtraction
  set i1n : Std.Usize := BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar with hi1ndef
  have hi1nval : i1n.val = n.val - 1 := by
    rw [hi1ndef]; show (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar).val = n.val - 1
    exact Nat.mod_eq_of_lt (by have := UScalar.hmax n; omega)
  have hsub : (n - 1#usize : Result (UScalar UScalarTy.Usize)) = ok i1n := by
    show n.sub (1#usize) = _
    unfold Aeneas.Std.UScalar.sub
    have h1 : (1#usize : Std.Usize).val = 1 := rfl
    rw [if_neg]
    · rfl
    · rw [h1]; omega
  rw [hsub, bind_ok]
  -- index
  have hival : i1n.val < heights.val.length := by rw [hi1nval]; omega
  rw [index_usize_value heights i1n hival, bind_ok]
  -- h = heights.val[n-1]! ≥ 1 > -1, so push
  have hge1 : (1 : Int) ≤ (heights.val[i1n.val]!).val := (hval i1n.val hival).1
  have hgt : heights.val[i1n.val]! > (-1)#i64 := by
    rw [gt_iff_lt, IScalar.lt_equiv]
    show ((-1)#i64).val < (heights.val[i1n.val]!).val
    have hneg : ((-1)#i64 : Std.I64).val = -1 := rfl
    omega
  rw [if_pos hgt]
  -- the push succeeds, giving a length-one vector w with w[0]! = hcast i1n
  obtain ⟨w, hpush, hwlen, hw0⟩ := push_new_eq (UScalar.hcast IScalarTy.I64 i1n)
  have hlift : (lift (UScalar.hcast IScalarTy.I64 i1n) : Result Std.I64) =
      ok (UScalar.hcast IScalarTy.I64 i1n) := rfl
  rw [hlift, bind_ok, hpush, bind_ok]
  refine ⟨w, ?_, hwlen, hw0⟩
  -- now apply no_push from state (w, h, i1n)
  rw [bind_tc_ok]
  apply loop0_no_push heights w (heights.val[i1n.val]!) n (i1n.val) i1n rfl
    (by rw [hi1nval]; omega) hlen
  intro j hj
  -- all heights equal heights.val 0 !, and max_right = heights.val[n-1]! = heights.val 0 !
  have hjlen : j < heights.val.length := by omega
  have heqq : (heights.val[j]!).val = (heights.val[0]!).val := heq j hjlen
  have hrefl : (heights.val[i1n.val]!).val = (heights.val[0]!).val := by
    exact heq i1n.val (by rw [hi1nval]; omega)
  apply (IScalar.le_equiv _ _).mpr
  rw [heqq, ← hrefl]

/-- One-step unfolding of loop1. -/
theorem loop1_unfold (rev_indices : alloc.vec.Vec Std.I64) (result : alloc.vec.Vec Std.I64)
    (m : Std.Usize) (k : Std.Usize) :
    Aegis.FindBuildings.find_buildings_loop1 rev_indices result m k =
      ((Aegis.FindBuildings.find_buildings_loop1.body rev_indices m result k) >>=
        fun r => match r with
          | .cont x =>
              Aegis.FindBuildings.find_buildings_loop1 rev_indices x.1 m x.2
          | .done x => ok x) := by
  conv_lhs => rw [Aegis.FindBuildings.find_buildings_loop1.eq_def]
  show Aeneas.Std.loop _ _ = _
  unfold Aeneas.Std.loop
  dsimp only []
  congr 1
  funext r
  match r with
  | .cont x =>
      show Aeneas.Std.loop _ x = Aegis.FindBuildings.find_buildings_loop1 rev_indices x.1 m x.2
      rfl
  | .done x => rfl

/-- Body reduction for loop1. -/
theorem loop1_body (rev_indices : alloc.vec.Vec Std.I64) (result : alloc.vec.Vec Std.I64)
    (m : Std.Usize) (k : Std.Usize) :
    Aegis.FindBuildings.find_buildings_loop1.body rev_indices m result k =
      (if k < m then do
          let i ← m - 1#usize
          let i1 ← i - k
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            rev_indices i1
          let result1 ← result.push i2
          let k1 ← k + 1#usize
          ok (ControlFlow.cont (result1, k1))
        else ok (ControlFlow.done result)) := by
  rw [Aegis.FindBuildings.find_buildings_loop1.body.eq_def]

/-- loop1 on the length-one case: starting from `k = 0`, `m = 1`, it pushes the single
    index `rev_indices[0]!` onto an empty result vector. -/
theorem loop1_value (rev_indices : alloc.vec.Vec Std.I64)
    (hlen : rev_indices.val.length = 1) :
    ∃ w : alloc.vec.Vec Std.I64,
      Aegis.FindBuildings.find_buildings_loop1 rev_indices (alloc.vec.Vec.new Std.I64)
        (1#usize) (0#usize) =
        ok w ∧ w.length = 1 ∧ w[0]! = rev_indices.val[0]! := by
  rw [loop1_unfold, loop1_body]
  -- evaluate the if: 0 < 1
  have h01 : (0#usize : Std.Usize) < 1#usize := by decide
  rw [if_pos h01]
  -- subtraction m - 1 = 0
  have hsub_m : ((1#usize : Std.Usize) - 1#usize : Result (UScalar UScalarTy.Usize)) =
      ok (0#usize) := by
    show (1#usize).sub (1#usize) = _
    unfold Aeneas.Std.UScalar.sub
    rw [if_neg (by have h1 : (1#usize : Std.Usize).val = 1 := rfl; omega)]
    rfl
  -- subtraction i - k = 0
  have hsub_0 : ((0#usize : Std.Usize) - 0#usize : Result (UScalar UScalarTy.Usize)) =
      ok (0#usize) := by
    show (0#usize).sub (0#usize) = _
    unfold Aeneas.Std.UScalar.sub
    rw [if_neg (by omega)]
    rfl
  -- index at 0
  have hidx : rev_indices.slice.index_usize (0#usize) =
      ok (rev_indices.val[0]!) := by
    have hz : (0#usize : Std.Usize).val = 0 := rfl
    have hlt : (0#usize : Std.Usize).val < rev_indices.slice.val.length := by
      rw [hz]
      show (0 : ℕ) < rev_indices.val.length
      omega
    have := index_usize_value rev_indices.slice (0#usize) hlt
    rw [hz] at this
    exact this
  -- the push of new
  obtain ⟨w, hpush, hwlen, hw0⟩ := push_new_eq (rev_indices.val[0]!)
  -- reduce the do-block
  have hblock :
      (do let i ← (1#usize : Std.Usize) - 1#usize
          let i1 ← i - (0#usize : Std.Usize)
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
            rev_indices i1
          let result1 ← (alloc.vec.Vec.new Std.I64).push i2
          let k1 ← (0#usize : Std.Usize) + 1#usize
          ok (ControlFlow.cont (result1, k1))) =
      (ok (ControlFlow.cont (w, (1#usize : Std.Usize))) :
        Result (ControlFlow ((alloc.vec.Vec Std.I64) × Std.Usize) (alloc.vec.Vec Std.I64))) := by
    have hidx' : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        rev_indices (0#usize)) = rev_indices.slice.index_usize (0#usize) := rfl
    have hadd : ((0#usize : Std.Usize) + 1#usize : Result (UScalar UScalarTy.Usize)) =
        ok (1#usize) := by
      show (0#usize).add (1#usize) = _
      unfold Aeneas.Std.UScalar.add
      simp only [Aeneas.Std.UScalar.tryMk, Aeneas.Std.UScalar.tryMkOpt]
      have hnb : System.Platform.numBits ≠ 0 := by
        have := System.Platform.numBits_pos; omega
      rw [dif_pos (by simp [hnb])]
      rfl
    rw [hsub_m, bind_ok, hsub_0, bind_ok, hidx', hidx, bind_ok, hpush, bind_ok, hadd, bind_ok]
  rw [hblock, bind_tc_ok]
  -- reduce the outer match on cont, then loop again with k = 1, which terminates
  have h11 : ¬ ((1#usize : Std.Usize) < 1#usize) := by decide
  have hiter2 : Aegis.FindBuildings.find_buildings_loop1 rev_indices w 1#usize 1#usize
      = ok w := by
    rw [loop1_unfold, loop1_body, if_neg h11, bind_tc_ok]
  exact ⟨w, hiter2, hwlen, hw0⟩

end Dev.FindBuildingsSpec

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
    intro r hr
    -- set n := length as a Usize
    set n : Std.Usize := Slice.len heights with hn_def
    have hnval : n.val = heights.val.length := by rw [hn_def]; exact Slice.len_val heights
    have hn1 : 1 ≤ n.val := by rw [hnval]; exact hlen1
    -- elem as raw index value
    have helem : ∀ i, i < heights.val.length → elem heights.val i = (heights.val[i]!).val := by
      intro i hi
      show (match heights.val[i]? with | some x => x.val | none => 0) = _
      have hsome : heights.val[i]? = some heights.val[i] := by
        rw [List.getElem?_eq_getElem hi]
      have hfac : heights.val[i]! = heights.val[i] := by
        rw [List.getElem!_eq_getElem?_getD, hsome]; rfl
      rw [hfac, hsome]
    -- rewrite heq and hval in terms of raw values
    have heq' : ∀ i, i < heights.val.length → (heights.val[i]!).val = (heights.val[0]!).val := by
      intro i hi
      have := heq i hi
      rw [helem i hi, helem 0 (by omega)] at this
      exact this
    have hval' : ∀ i, i < heights.val.length →
        (1 : Int) ≤ (heights.val[i]!).val ∧ (heights.val[i]!).val ≤ 1000000000 := by
      intro i hi
      have := hval i hi
      rw [helem i hi] at this
      exact this
    -- unfold find_buildings
    have hnne : n ≠ 0#usize := by
      intro h
      have : n.val = 0 := by rw [h]; rfl
      omega
    have hfind : Aegis.FindBuildings.find_buildings heights =
        (do let rev_indices ← Aegis.FindBuildings.find_buildings_loop0 heights
              (alloc.vec.Vec.new Std.I64) (-1)#i64 n
            let m := alloc.vec.Vec.len rev_indices
            Aegis.FindBuildings.find_buildings_loop1 rev_indices
              (alloc.vec.Vec.new Std.I64) m 0#usize) := by
      show Aegis.FindBuildings.find_buildings heights = _
      unfold Aegis.FindBuildings.find_buildings
      rw [if_neg hnne]
    -- apply loop0_value
    obtain ⟨v, hv0, hvlen, hv0val⟩ :=
      Dev.FindBuildingsSpec.loop0_value heights n hn1 hnval hval' heq'
    -- len v as a Usize equals 1
    have hmv : (alloc.vec.Vec.len v) = 1#usize := by
      have h1 : (alloc.vec.Vec.len v).val = (1#usize : Std.Usize).val := by
        show (v.length : ℕ) = 1
        rw [hvlen]
      exact UScalar.val_eq_imp_iff.mpr h1
    -- find_buildings heights = find_buildings_loop1 v new 1 0
    have hbld : Aegis.FindBuildings.find_buildings heights =
        Aegis.FindBuildings.find_buildings_loop1 v
          (alloc.vec.Vec.new Std.I64) (1#usize) 0#usize := by
      rw [hfind, hv0, bind_ok, hmv]
    -- r is the loop1 result
    have hr' : Aegis.FindBuildings.find_buildings_loop1 v
        (alloc.vec.Vec.new Std.I64) (1#usize) 0#usize = ok r := by
      rw [← hbld]; exact hr
    -- apply loop1_value
    have hlen_eq : v.val.length = 1 := hvlen
    obtain ⟨w, hw1, hwlen, hw0⟩ :=
      Dev.FindBuildingsSpec.loop1_value v hlen_eq
    -- combine: r = w
    have hrw : r = w := by
      rw [hr'] at hw1
      exact Aeneas.Std.Result.ok.injEq.mp hw1
    subst hrw
    refine ⟨hwlen, ?_⟩
    -- elem r.val 0 = (len heights) - 1
    have hr0lt : 0 < r.val.length := by
      show 0 < r.length; rw [hwlen]; exact Nat.one_pos
    have helem0 : elem r.val 0 = (r.val[0]!).val := by
      show (match r.val[0]? with | some x => x.val | none => 0) = _
      have hsome : r.val[0]? = some r.val[0] := by
        rw [List.getElem?_eq_getElem hr0lt]
      have hfac : r.val[0]! = r.val[0] := by
        rw [List.getElem!_eq_getElem?_getD, hsome]; rfl
      rw [hfac, hsome]
    rw [helem0]
    rw [show (r.val[0]! : Std.I64) = v[0]! from hw0]
    rw [hv0val]
    -- v[0]! = hcast (... (n.val - 1)), its val = n.val - 1
    have hcast := Dev.FindBuildingsSpec.hcast_value
      (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar) (by
        have hle : UScalarTy.Usize.numBits ≤ 64 := System.Platform.numBits_le
        show (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1)).toNat < 2^63
        rw [BitVec.toNat_ofNat]
        calc (n.val - 1) % 2 ^ UScalarTy.Usize.numBits ≤ n.val - 1 := Nat.mod_le _ _
          _ ≤ 99999 := by omega
          _ < 2^63 := by norm_num)
    rw [hcast]
    -- the UScalar value equals n.val - 1 (mod is identity here since n.val - 1 < 2^numBits)
    have hval_eq : (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1) #uscalar).val
        = n.val - 1 := by
      show (BitVec.ofNat UScalarTy.Usize.numBits (n.val - 1)).toNat = n.val - 1
      rw [BitVec.toNat_ofNat]
      have hle : UScalarTy.Usize.numBits ≤ 64 := System.Platform.numBits_le
      have hbig : n.val - 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
        calc n.val - 1 ≤ 99999 := by omega
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
      exact Nat.mod_eq_of_lt hbig
    rw [hval_eq, ← hnval]
    have : 1 ≤ n.val := hn1
    push_cast
    omega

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
