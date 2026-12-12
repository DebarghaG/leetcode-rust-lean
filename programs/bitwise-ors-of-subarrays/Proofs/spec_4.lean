import Aegis.SubarrayBitwiseORs.Code.Funs

/-
Proof of `spec_4` (bitwise-ors-of-subarrays).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.SubarrayBitwiseORs.SpecHelpers

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.SubarrayBitwiseORs

/-- Peel one successful bind: if `bind op f = ok r`, then `op = ok a` for some
`a` and `f a = ok r`.  Here we only need the case split on `op`. -/
theorem bind_ret_peel {α β : Type u} (op : Result α) (f : α → Result β)
    (r : β) (h : Aeneas.Std.bind op f = ok r) :
    ∃ a, op = ok a ∧ f a = ok r := by
  cases op with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | div => simp at h
  | vis i k => simp at h

/-- If peeling an `ok` off `tryMk n` succeeds, the resulting value has nat-value
`n`. -/
theorem UScalar_tryMk_val (n : ℕ) (z : Std.Usize)
    (h : (UScalar.tryMk UScalarTy.Usize n : Result Std.Usize) = ok z) :
    z.val = n := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt at h
  split at h
  · have h2 : (ok (UScalar.ofNatCore n _) : Result Std.Usize) = ok z := h
    simp only [Result.ok.injEq] at h2
    rw [← h2]; rfl
  · exact absurd h (by simp)

/-- If peeling an `ok` off `t + 1#usize` succeeds, the resulting value has
nat-value `t.val + 1`. -/
theorem UScalar_add_one_val (t : Std.Usize) (t1 : Std.Usize)
    (hg : (t + 1#usize : Result Std.Usize) = ok t1) :
    t1.val = t.val + 1 := by
  have hg' : Aeneas.Std.UScalar.add t (1#usize) = ok t1 := hg
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk at hg'
  exact UScalar_tryMk_val _ _ hg'

private def loopK {α : Type u} {β : Type v}
    (body : α → Result (ControlFlow α β)) :
    ControlFlow α β → Result β := fun r =>
  match r with
  | cont x => loop body x
  | done x => ok x

theorem loop_unfold {α : Type u} {β : Type v}
    (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = Aeneas.Std.bind (body x) (loopK body) := by
  unfold loop
  rfl

/-- If peeling an `ok` off `tryMk x` succeeds, the resulting value has
integer-value `x`. -/
theorem IScalar_tryMk_val (x : ℤ) (z : Std.I64)
    (h : (IScalar.tryMk IScalarTy.I64 x : Result Std.I64) = ok z) :
    z.val = x := by
  unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt at h
  split at h
  · have h2 : (ok (IScalar.ofIntCore x _) : Result Std.I64) = ok z := h
    simp only [Result.ok.injEq] at h2
    rw [← h2]; exact IScalar.ofInt_val_eq _
  · exact absurd h (by simp)

/-- If peeling an `ok` off `count + 1#i64` succeeds, the resulting value has
nat-value `count.val + 1`. -/
theorem IScalar_add_one_val (count : Std.I64) (count2 : Std.I64)
    (hg : (count + 1#i64 : Result Std.I64) = ok count2) :
    count2.val = count.val + 1 := by
  have hg' : Aeneas.Std.IScalar.add count (1#i64) = ok count2 := hg
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk at hg'
  exact IScalar_tryMk_val _ _ hg'

/-- The insert-loop count bound: starting the insert loop at state `t`, if it
returns `ok`, the resulting count is at most `count + (len next - t)`. -/
theorem insert_count_bound
    (next : alloc.vec.Vec Std.I64) :
    ∀ (k : ℕ) (cap : Std.Usize) (table : alloc.vec.Vec Std.I64) (used : Std.Usize)
      (count : Std.I64) (t : Std.Usize)
      (res : Std.Usize × (alloc.vec.Vec Std.I64) × Std.Usize × Std.I64),
      (alloc.vec.Vec.len next : ℕ) - (t : ℕ) = k →
      subarray_bitwise_o_rs_loop1_loop1 cap table used count next t = ok res →
        res.2.2.2 ≤ count + (Int.ofNat (Nat.sub (alloc.vec.Vec.len next : ℕ) (t : ℕ))) := by
  intro k
  induction k with
  | zero =>
    intro cap table used count t res hk hloop
    have hge : (alloc.vec.Vec.len next : ℕ) ≤ (t : ℕ) := Nat.le_of_sub_eq_zero hk
    rw [subarray_bitwise_o_rs_loop1_loop1.eq_def, loop_unfold] at hloop
    have hbody : subarray_bitwise_o_rs_loop1_loop1.body next cap table used count t
        = ok (done (cap, table, used, count)) := by
      unfold subarray_bitwise_o_rs_loop1_loop1.body
      simp only [alloc.vec.Vec.len]
      rw [if_neg (by exact fun h => absurd (h.trans_le hge) (lt_irrefl _))]
    simp only [] at hloop
    rw [hbody] at hloop
    simp only [Aeneas.Std.bind_ok] at hloop
    have hres : res = (cap, table, used, count) := by
      have := hloop
      simp only [loopK] at this
      exact (Result.ok.injEq .. ▸ this).symm
    subst hres
    simp
  | succ k ih =>
    intro cap table used count t res hk hloop
    have hlt : t < alloc.vec.Vec.len next := by
      have : (t : ℕ) < (alloc.vec.Vec.len next : ℕ) := by omega
      exact this
    rw [subarray_bitwise_o_rs_loop1_loop1.eq_def, loop_unfold] at hloop
    simp only [] at hloop
    -- reduce body to the then-branch do-block
    have hbody : subarray_bitwise_o_rs_loop1_loop1.body next cap table used count t
        = (do
          let val ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) next t
          let i1 ← used + 1#usize
          let i2 ← i1 * 10#usize
          let i3 ← cap * 7#usize
          if i2 > i3 then
            let new_cap ← cap * 2#usize
            let new_table ← subarray_bitwise_o_rs_loop1_loop1_loop0 new_cap (alloc.vec.Vec.new Std.I64) 0#usize
            let new_table1 ← subarray_bitwise_o_rs_loop1_loop1_loop1 table new_cap new_table 0#usize
            let mask ← new_cap - 1#usize
            let i4 ← lift (IScalar.hcast UScalarTy.Usize val)
            let h ← lift (i4 &&& mask)
            let h1 ← subarray_bitwise_o_rs_loop1_loop1_loop2 new_table1 val mask h
            let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) new_table1 h1
            let (table1, used1, count1) ←
              if i5 = (-1)#i64 then
                do
                  let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) new_table1 h1
                  let used2 ← used + 1#usize
                  let count2 ← count + 1#i64
                  ok (index_mut_back val, used2, count2)
                else ok (new_table1, used, count)
            let t1 ← t + 1#usize
            ok (cont (new_cap, table1, used1, count1, t1))
          else
            let mask ← cap - 1#usize
            let i4 ← lift (IScalar.hcast UScalarTy.Usize val)
            let h ← lift (i4 &&& mask)
            let h1 ← subarray_bitwise_o_rs_loop1_loop1_loop3 table val mask h
            let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) table h1
            let (table1, used1, count1) ←
              if i5 = (-1)#i64 then
                do
                  let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) table h1
                  let used2 ← used + 1#usize
                  let count2 ← count + 1#i64
                  ok (index_mut_back val, used2, count2)
                else ok (table, used, count)
            let t1 ← t + 1#usize
            ok (cont (cap, table1, used1, count1, t1))) := by
      unfold subarray_bitwise_o_rs_loop1_loop1.body
      simp only [alloc.vec.Vec.len]
      rw [if_pos hlt]
    rw [hbody] at hloop
    -- Now peel the outer bind: the do-block is `bind (index next t) g`.
    obtain ⟨state, hstate, hrest⟩ := bind_ret_peel _ _ _ hloop
    -- Peel `index next t` from the do-block.
    obtain ⟨val, hidx, hg⟩ := bind_ret_peel
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) next t) _ _ hstate
    -- Peel the three pure-arithmetic binds before the `if`.
    obtain ⟨_, _, hg1⟩ := bind_ret_peel _ _ _ hg
    obtain ⟨i2, _, hg2⟩ := bind_ret_peel _ _ _ hg1
    obtain ⟨i3, _, hg3⟩ := bind_ret_peel _ _ _ hg2
    -- A finishing lemma combining the IH with the per-branch count bound.
    have finish : ∀ (cap' : Std.Usize) (table1 : alloc.vec.Vec Std.I64) (used1 : Std.Usize)
        (count1 : Std.I64) (t1 : Std.Usize),
        (alloc.vec.Vec.len next : ℕ) - (t1 : ℕ) = k →
        subarray_bitwise_o_rs_loop1_loop1 cap' table1 used1 count1 next t1 = ok res →
        (count1 : ℤ) ≤ (count : ℤ) + 1 →
        res.2.2.2 ≤ count + Int.ofNat ((alloc.vec.Vec.len next : ℕ).sub (t : ℕ)) := by
      intro cap' table1 used1 count1 t1 hk' hrec hc1
      have hih := ih cap' table1 used1 count1 t1 res hk' hrec
      -- hih : ↑res.2.2.2 ≤ ↑count1 + Int.ofNat (len next - t1)
      have hgoal : (res.2.2.2 : ℤ) ≤ (count1 : ℤ) + Int.ofNat k := by
        have : ((alloc.vec.Vec.len next : ℕ).sub (t1 : ℕ)) = k := hk'
        rw [this] at hih
        exact hih
      have hcount : (count1 : ℤ) ≤ (count : ℤ) + 1 := by exact_mod_cast hc1
      have hk1 : (Int.ofNat (k + 1) : ℤ) = (Int.ofNat k : ℤ) + 1 := by
        norm_cast
      have hfin : (res.2.2.2 : ℤ) ≤ (count : ℤ) + Int.ofNat (k + 1) := by omega
      have htk : ((alloc.vec.Vec.len next : ℕ).sub (t : ℕ)) = k + 1 := hk
      rw [htk]
      exact_mod_cast hfin
    -- Peel the branch condition and the binds within the then-branch.
    rcases lt_or_ge i3 i2 with hbranch | hbranch
    · -- then-branch
      rw [if_pos hbranch] at hg3
      -- Peel binds: new_cap, new_table, new_table1, mask, i4, h, h1, i5.
      obtain ⟨new_cap, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨new_table, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨new_table1, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨mask, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨i4, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨h, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨h1, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨i5, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      -- Inner if on `i5 = (-1)#i64`.
      rcases eq_or_ne i5 ((-1)#i64) with hcase | hcase
      · rw [if_pos hcase] at hg3
        -- The outer bind's op is `let (table1,used1,count1) ← (inner do-block)`.
        obtain ⟨a, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
        -- Peel the inner do-block: index_mut, used2, count2 (chain is `ha`).
        obtain ⟨_, _, ha⟩ := bind_ret_peel _ _ _ ha
        obtain ⟨used2, _, ha⟩ := bind_ret_peel _ _ _ ha
        obtain ⟨count2, hc2eq, ha⟩ := bind_ret_peel _ _ _ ha
        -- ha : ok (_, used2, count2) = ok a  (first component is index_mut_back val)
        have ha22 : a.2.2 = count2 := by
          have h := ha; simp only [Result.ok.injEq] at h
          exact (congrArg (·.2.2) h).symm
        -- peel the t1 bind from hg3
        obtain ⟨t1, hg3t, hg3t'⟩ := bind_ret_peel _ _ _ hg3
        have hst : state = cont (new_cap, a.1, a.2.1, a.2.2, t1) := by
          have h := hg3t'; simp only [Result.ok.injEq] at h
          exact h.symm
        subst hst
        have ht1 : (t1 : ℕ) = (t : ℕ) + 1 := UScalar_add_one_val t t1 hg3t
        have hc2 : count2.val = count.val + 1 := IScalar_add_one_val count count2 hc2eq
        refine finish new_cap a.1 a.2.1 a.2.2 t1 ?_ ?_ ?_
        · omega
        · show loop (fun (cap1, table1, used1, count1, t1) =>
                subarray_bitwise_o_rs_loop1_loop1.body next cap1 table1 used1 count1 t1)
              (new_cap, a.1, a.2.1, a.2.2, t1) = ok res
          exact hrest
        · have hcv : (a.2.2 : ℤ) = (count : ℤ) + 1 := by
            rw [ha22]
            have h := hc2
            have hcast : ((count2.val : ℤ)) = ((count.val : ℤ) + 1) := by exact_mod_cast h
            simpa using hcast
          exact le_of_eq hcv
      · rw [if_neg hcase] at hg3
        -- else: ok (table, used, count) directly bound to (table1, used1, count1)
        obtain ⟨a, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
        obtain ⟨t1, hg3t, hg3t'⟩ := bind_ret_peel _ _ _ hg3
        have ha_eq : (new_table1, used, count) = a := by
          have h := ha; simp only [Result.ok.injEq] at h; exact h
        have ha22 : a.2.2 = count := by rw [← ha_eq]
        have hst : state = cont (new_cap, a.1, a.2.1, a.2.2, t1) := by
          have h := hg3t'; simp only [Result.ok.injEq] at h
          exact h.symm
        subst hst
        have ht1 : (t1 : ℕ) = (t : ℕ) + 1 := UScalar_add_one_val t t1 hg3t
        refine finish new_cap a.1 a.2.1 a.2.2 t1 ?_ ?_ ?_
        · omega
        · show loop (fun (cap1, table1, used1, count1, t1) =>
                subarray_bitwise_o_rs_loop1_loop1.body next cap1 table1 used1 count1 t1)
              (new_cap, a.1, a.2.1, a.2.2, t1) = ok res
          exact hrest
        · have hcv : (a.2.2 : ℤ) = (count : ℤ) := congrArg (fun x : Std.I64 => (x : ℤ)) ha22
          simp [hcv]
    · -- else-branch (i2 ≤ i3): the `if i2 > i3` is false.
      rw [if_neg (not_lt.mpr hbranch)] at hg3
      -- Peel binds: mask, i4, h, h1, i5.
      obtain ⟨mask, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨i4, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨h, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨h1, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨i5, _, hg3⟩ := bind_ret_peel _ _ _ hg3
      rcases eq_or_ne i5 ((-1)#i64) with hcase | hcase
      · rw [if_pos hcase] at hg3
        obtain ⟨a, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
        obtain ⟨_, _, ha⟩ := bind_ret_peel _ _ _ ha
        obtain ⟨used2, _, ha⟩ := bind_ret_peel _ _ _ ha
        obtain ⟨count2, hc2eq, ha⟩ := bind_ret_peel _ _ _ ha
        have ha22 : a.2.2 = count2 := by
          have h := ha; simp only [Result.ok.injEq] at h
          exact (congrArg (·.2.2) h).symm
        obtain ⟨t1, hg3t, hg3t'⟩ := bind_ret_peel _ _ _ hg3
        have hst : state = cont (cap, a.1, a.2.1, a.2.2, t1) := by
          have h := hg3t'; simp only [Result.ok.injEq] at h
          exact h.symm
        subst hst
        have ht1 : (t1 : ℕ) = (t : ℕ) + 1 := UScalar_add_one_val t t1 hg3t
        have hc2 : count2.val = count.val + 1 := IScalar_add_one_val count count2 hc2eq
        refine finish cap a.1 a.2.1 a.2.2 t1 ?_ ?_ ?_
        · omega
        · show loop (fun (cap1, table1, used1, count1, t1) =>
                subarray_bitwise_o_rs_loop1_loop1.body next cap1 table1 used1 count1 t1)
              (cap, a.1, a.2.1, a.2.2, t1) = ok res
          exact hrest
        · have hcv : (a.2.2 : ℤ) = (count : ℤ) + 1 := by
            rw [ha22]
            have hcast : ((count2.val : ℤ)) = ((count.val : ℤ) + 1) := by exact_mod_cast hc2
            simpa using hcast
          exact le_of_eq hcv
      · rw [if_neg hcase] at hg3
        obtain ⟨a, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
        obtain ⟨t1, hg3t, hg3t'⟩ := bind_ret_peel _ _ _ hg3
        have ha_eq : (table, used, count) = a := by
          have h := ha; simp only [Result.ok.injEq] at h; exact h
        have ha22 : a.2.2 = count := by rw [← ha_eq]
        have hst : state = cont (cap, a.1, a.2.1, a.2.2, t1) := by
          have h := hg3t'; simp only [Result.ok.injEq] at h
          exact h.symm
        subst hst
        have ht1 : (t1 : ℕ) = (t : ℕ) + 1 := UScalar_add_one_val t t1 hg3t
        refine finish cap a.1 a.2.1 a.2.2 t1 ?_ ?_ ?_
        · omega
        · show loop (fun (cap1, table1, used1, count1, t1) =>
                subarray_bitwise_o_rs_loop1_loop1.body next cap1 table1 used1 count1 t1)
              (cap, a.1, a.2.1, a.2.2, t1) = ok res
          exact hrest
        · have hcv : (a.2.2 : ℤ) = (count : ℤ) := congrArg (fun x : Std.I64 => (x : ℤ)) ha22
          simp [hcv]

/-- The length of a vector built from a list. -/
theorem vec_from_len {l : List Std.I64} (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).len.val = l.length := by
  show (Data.ListN.ListN.toList (Data.ListN.ListN.fromList l)).length = l.length
  rw [Data.ListN.ListN.from_to_inverse]

/-- The length of a pushed vector. -/
theorem push_len (v : Std.I64) (next : alloc.vec.Vec Std.I64)
    (res : alloc.vec.Vec Std.I64) (h : alloc.vec.Vec.push next v = ok res) :
    res.len.val = next.len.val + 1 := by
  unfold Aeneas.Std.alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rename_i hcond
    simp only [Result.ok.injEq] at h
    rw [← h, vec_from_len, List.length_concat]
    rfl
  · rename_i hcond
    exact absurd h (by simp)

/-- Length bound for the dedup loop: the result length is at most the starting
length plus the number of iterations (`len prev - p`). -/
theorem loop1_loop0_len_le
    (prev : alloc.vec.Vec Std.I64) (a : Std.I64) :
    ∀ (k : ℕ) (next : alloc.vec.Vec Std.I64) (p : Std.Usize) (res : alloc.vec.Vec Std.I64),
      (prev.len : ℕ) - (p : ℕ) = k →
      subarray_bitwise_o_rs_loop1_loop0 prev a next p = ok res →
        (res.len : ℕ) ≤ (next.len : ℕ) + k := by
  intro k
  induction k with
  | zero =>
    intro next p res hp hloop
    have hge : (prev.len : ℕ) ≤ (p : ℕ) := Nat.le_of_sub_eq_zero hp
    rw [subarray_bitwise_o_rs_loop1_loop0.eq_def, loop_unfold] at hloop
    have hbody : subarray_bitwise_o_rs_loop1_loop0.body prev a next p
        = ok (done next) := by
      unfold subarray_bitwise_o_rs_loop1_loop0.body
      simp only [alloc.vec.Vec.len]
      rw [if_neg (by exact fun h => absurd (h.trans_le hge) (lt_irrefl _))]
    simp only [] at hloop
    rw [hbody] at hloop
    simp only [Aeneas.Std.bind_ok] at hloop
    have hres : res = next := (Result.ok.injEq .. ▸ hloop).symm
    subst hres
    simp
  | succ k ih =>
    intro next p res hp hloop
    have hlt : p < prev.len := by
      have : (p : ℕ) < (prev.len : ℕ) := by omega
      exact this
    rw [subarray_bitwise_o_rs_loop1_loop0.eq_def, loop_unfold] at hloop
    simp only [] at hloop
    have hbody : subarray_bitwise_o_rs_loop1_loop0.body prev a next p
        = (do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) prev p
          let v ← lift (i1 ||| a)
          let dup ← subarray_bitwise_o_rs_loop1_loop0_loop0 next v false 0#usize
          let next1 ← if dup then ok next else alloc.vec.Vec.push next v
          let p1 ← p + 1#usize
          ok (cont (next1, p1))) := by
      unfold subarray_bitwise_o_rs_loop1_loop0.body
      simp only [alloc.vec.Vec.len]
      rw [if_pos hlt]
    rw [hbody] at hloop
    obtain ⟨state, hstate, hrest⟩ := bind_ret_peel _ _ _ hloop
    obtain ⟨i1, _, hg1⟩ := bind_ret_peel _ _ _ hstate
    obtain ⟨v, _, hg2⟩ := bind_ret_peel _ _ _ hg1
    obtain ⟨dup, _, hg3⟩ := bind_ret_peel _ _ _ hg2
    rcases eq_or_ne dup true with hcase | hcase
    · -- dup = true: next1 = next
      rw [if_pos hcase] at hg3
      obtain ⟨next1, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨p1, hp1t, hp1t'⟩ := bind_ret_peel _ _ _ hg3
      have ha_eq : next = next1 := by
        have h := ha; simp only [Result.ok.injEq] at h; exact h
      have hst : state = cont (next1, p1) := by
        have h := hp1t'; simp only [Result.ok.injEq] at h
        exact h.symm
      subst hst
      have hp1 : (p1 : ℕ) = (p : ℕ) + 1 := UScalar_add_one_val p p1 hp1t
      have hih := ih next1 p1 res (by omega) hrest
      have hlen : (next.len : ℕ) = (next1.len : ℕ) := by rw [ha_eq]
      omega
    · -- dup ≠ true: next1 = push next v, length +1
      rw [if_neg hcase] at hg3
      obtain ⟨next1, ha, hg3⟩ := bind_ret_peel _ _ _ hg3
      obtain ⟨p1, hp1t, hp1t'⟩ := bind_ret_peel _ _ _ hg3
      have hst : state = cont (next1, p1) := by
        have h := hp1t'; simp only [Result.ok.injEq] at h
        exact h.symm
      subst hst
      have hp1 : (p1 : ℕ) = (p : ℕ) + 1 := UScalar_add_one_val p p1 hp1t
      have hlen : (next1.len : ℕ) = (next.len : ℕ) + 1 := push_len v next next1 ha
      have hih := ih next1 p1 res (by omega) hrest
      omega

end Aegis.SubarrayBitwiseORs

end -- Aegis.SubarrayBitwiseORs.SpecHelpers

/-!
# Specifications of `Aegis.SubarrayBitwiseORs.subarray_bitwise_o_rs`

LeetCode problem `bitwise-ors-of-subarrays`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  set_option autoImplicit false

  namespace AegisSpec.SubarrayBitwiseORs

  open Aegis.SubarrayBitwiseORs

  def vals (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

  def bor (a b : ℤ) : ℤ := ((a.toNat ||| b.toNat : ℕ) : ℤ)

  def band (a b : ℤ) : ℤ := ((a.toNat &&& b.toNat : ℕ) : ℤ)

  def listOr (l : List ℤ) : ℤ := l.foldl bor 0

  def entry (l : List Std.I64) (i : ℕ) : Option ℤ := (l[i]?).map (fun x => x.val)

  def segOr (arr : Slice Std.I64) (i j : ℕ) : ℤ :=
    listOr (((vals arr).drop i).take (j + 1 - i))

  def subarrayORs (arr : Slice Std.I64) : Set ℤ :=
    {v | ∃ i j : ℕ, i ≤ j ∧ j < arr.val.length ∧ v = segOr arr i j}

  def elemVals (arr : Slice Std.I64) : Set ℤ :=
    {v | ∃ (i : ℕ) (_h : i < arr.val.length), (arr.val[i]).val = v}

  def numSubarrays (n : ℕ) : ℕ := n * (n + 1) / 2

  /-- Let n = len(arr), and let O = { v | there exist integers i and j with 0 <= i <= j < n and v = arr[i] OR arr[i+1] OR ... OR arr[j] }, where OR is bitwise OR on non-negative integers. Whenever the function returns a result r, the mathematical integer value of r equals |O|, the number of distinct bitwise ORs of all non-empty contiguous subarrays of arr, counting each distinct value once.
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000, where arr[i] denotes the mathematical integer value of the i-th 64-bit element. All indices are 0-based. -/
  theorem spec_1
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000) :
      ∀ r : Std.I64,
        subarray_bitwise_o_rs arr = ok r → r.val = ((subarrayORs arr).ncard : ℤ) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hlen_upper : arr.val.length ≤ 50000)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000), ∀ r : Std.I64,
          subarray_bitwise_o_rs arr = ok r → r.val = ((subarrayORs arr).ncard : ℤ)) := by
    sorry

  /-- The function returns a result r and does not fail: for every arr satisfying the preconditions, there is no overflow, out-of-bounds access, panic, or other failure.
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000, where arr[i] denotes the mathematical integer value of the i-th 64-bit element. All indices are 0-based. -/
  theorem spec_2
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000) :
      ∃ r : Std.I64, subarray_bitwise_o_rs arr = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hlen_upper : arr.val.length ≤ 50000)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000), ∃ r : Std.I64, subarray_bitwise_o_rs arr = ok r) := by
    sorry

  /-- Whenever the function returns a result r, r >= |{ x | there exists an integer i with 0 <= i < len(arr) and x = arr[i] }|, the number of distinct values that occur as elements of arr.
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000. All indices are 0-based. -/
  theorem spec_3
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000) :
      ∀ r : Std.I64,
        subarray_bitwise_o_rs arr = ok r → ((elemVals arr).ncard : ℤ) ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hlen_upper : arr.val.length ≤ 50000)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000), ∀ r : Std.I64,
          subarray_bitwise_o_rs arr = ok r → ((elemVals arr).ncard : ℤ) ≤ r.val) := by
    sorry

 /-- The finite set of index pairs `(i, j)` with `i ≤ j < n`. -/
  def pairFinset (n : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 ≤ p.2)

  theorem pairFinset_card (n : ℕ) : (pairFinset n).card = numSubarrays n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have hstep : (pairFinset (n + 1)).card = (pairFinset n).card + (n + 1) := by
          have hunion : pairFinset (n + 1) = pairFinset n ∪
              (Finset.range (n + 1)).image (fun i => (i, n)) := by
            ext p
            simp only [pairFinset, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Finset.mem_union, Finset.mem_image]
            obtain ⟨a, b⟩ := p
            simp only
            constructor
            · rintro ⟨⟨hi, hj⟩, hij⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | hjn
              · exact Or.inl ⟨⟨Nat.lt_of_le_of_lt hij hjn, hjn⟩, hij⟩
              · exact Or.inr ⟨a, hi, Prod.ext rfl hjn.symm⟩
            · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨i, ha, hbn⟩)
              · exact ⟨⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj⟩, hij⟩
              · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hbn
                exact ⟨⟨ha, Nat.lt_succ_self n⟩, Nat.le_of_lt_succ ha⟩
          rw [hunion]
          rw [Finset.card_union_of_disjoint]
          · congr 1
            rw [Finset.card_image_of_injective _ (by
              intro a b hab; simpa using hab)]
            simp
          · rw [Finset.disjoint_left]
            rintro p hp1 hp2
            simp only [pairFinset, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Finset.mem_image] at hp1 hp2
            obtain ⟨_, hj⟩ := hp1
            obtain ⟨_, _, heq⟩ := hp2
            rw [Prod.ext_iff] at heq
            omega
        rw [hstep, ih, numSubarrays]
        have ht := Nat.triangle_succ (n + 1)
        -- ht : (n+1+1)*(n+1+1-1)/2 = (n+1)*(n+1-1)/2 + (n+1)
        simp only [Nat.add_sub_cancel] at ht
        -- ht : (n+1+1)*(n+1)/2 = (n+1)*n/2 + (n+1)
        have e1 : (n + 1 + 1) * (n + 1) = (n + 1) * (n + 2) := by ring
        have e2 : (n + 1) * n = n * (n + 1) := by ring
        rw [e1, e2] at ht
        -- ht : (n+1)*(n+2)/2 = n*(n+1)/2 + (n+1)
        exact ht.symm

  /-- The finite set of index pairs has the right cardinality. -/
  theorem pairSet_finite (n : ℕ) : (pairFinset n : Set (ℕ × ℕ)).Finite :=
    (pairFinset n).finite_toSet

  /-- The number of distinct subarray ORs is at most the number of subarrays. -/
  theorem subarrayORs_ncard_le (arr : Slice Std.I64) :
      (subarrayORs arr).ncard ≤ numSubarrays arr.val.length := by
    have hsub : subarrayORs arr ⊆
        (fun p : ℕ × ℕ => segOr arr p.1 p.2) '' (pairFinset arr.val.length : Set (ℕ × ℕ)) := by
      rintro v ⟨i, j, hij, hj, rfl⟩
      refine ⟨(i, j), ?_, rfl⟩
      simp only [Finset.mem_coe, pairFinset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      exact ⟨⟨Nat.lt_of_le_of_lt hij hj, hj⟩, hij⟩
    calc (subarrayORs arr).ncard
        ≤ ((fun p : ℕ × ℕ => segOr arr p.1 p.2) '' (pairFinset arr.val.length : Set (ℕ × ℕ))).ncard :=
          Set.ncard_le_ncard hsub ((pairSet_finite _).image _)
      _ ≤ (pairFinset arr.val.length : Set (ℕ × ℕ)).ncard :=
          Set.ncard_image_le (pairSet_finite _)
      _ = (pairFinset arr.val.length).card := Set.ncard_coe_finset _
      _ = numSubarrays arr.val.length := pairFinset_card _

 /-- Arithmetic recurrence for the triangle-number counting function. -/
  theorem numSubarrays_succ (m : ℕ) :
      numSubarrays (m + 1) = numSubarrays m + (m + 1) := by
    unfold numSubarrays
    have ht := Nat.triangle_succ (m + 1)
    simp only [Nat.add_sub_cancel] at ht
    have e1 : (m + 1 + 1) * (m + 1) = (m + 1) * (m + 2) := by ring
    have e2 : (m + 1) * m = m * (m + 1) := by ring
    rw [e1, e2] at ht
    omega

/-- Outer-loop invariant: with `prev` of length `m` and index value `m`, the
final result `r` of loop1 satisfies `r + numSubarrays m ≤ count +
numSubarrays n`, where `n = len(arr)` and `m ≤ n`.  Proved by induction on the
remaining number of iterations `k = n - m`. -/
  theorem loop1_bound (arr : Slice Std.I64) :
      ∀ (r : Std.I64) (k n : ℕ) (cap : Std.Usize) (table : alloc.vec.Vec Std.I64)
        (used : Std.Usize) (count : Std.I64) (prev : alloc.vec.Vec Std.I64)
        (idx : Std.Usize),
        n - (idx : ℕ) = k → prev.len.val ≤ (idx : ℕ) → n = arr.val.length →
        (idx : ℕ) ≤ n →
        subarray_bitwise_o_rs_loop1 arr cap table used count prev idx = ok r →
          r.val + numSubarrays (idx : ℕ) ≤ count.val + numSubarrays n := by
    intro r k
    induction k with
    | zero =>
      intro n cap table used count prev idx hrem hprev hn hmn hloop
      -- k = 0 means n = idx.val, so idx ≥ len arr: else-branch, done count.
      have hi : (Slice.len arr : ℕ) = n := hn.symm
      have hge : (idx : ℕ) ≥ Slice.len arr := by omega
      have hlt : ¬ idx < Slice.len arr := by
        intro h
        have : (idx : ℕ) < (Slice.len arr : ℕ) := h
        omega
      have hidxn : (idx : ℕ) = n := by omega
      rw [subarray_bitwise_o_rs_loop1.eq_def, loop_unfold] at hloop
      dsimp only at hloop
      have hbody : subarray_bitwise_o_rs_loop1.body arr cap table used count prev idx
          = ok (ControlFlow.done count) := by
        unfold subarray_bitwise_o_rs_loop1.body
        rw [if_neg hlt]
      rw [hbody] at hloop
      simp only [Aeneas.Std.bind_ok] at hloop
      have hr : r = count := by
        have h := hloop
        exact (Result.ok.injEq .. ▸ h.symm)
      subst hr
      rw [hidxn]
    | succ k ih =>
      intro n cap table used count prev idx hrem hprev hn hmn hloop
      -- idx.val < n = len arr: then-branch.
      have hi : (Slice.len arr : ℕ) = n := hn.symm
      have hlt : idx < Slice.len arr := by
        have : (idx : ℕ) < (Slice.len arr : ℕ) := by omega
        exact this
      rw [subarray_bitwise_o_rs_loop1.eq_def, loop_unfold] at hloop
      dsimp only at hloop
      have hbody : subarray_bitwise_o_rs_loop1.body arr cap table used count prev idx
          = (do
            let a ← Slice.index_usize arr idx
            let next ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) a
            let next1 ← subarray_bitwise_o_rs_loop1_loop0 prev a next 0#usize
            let (cap1, table1, used1, count1) ←
              subarray_bitwise_o_rs_loop1_loop1 cap table used count next1 0#usize
            let idx1 ← idx + 1#usize
            ok (ControlFlow.cont (cap1, table1, used1, count1, next1, idx1))) := by
        unfold subarray_bitwise_o_rs_loop1.body
        rw [if_pos hlt]
      rw [hbody] at hloop
      obtain ⟨state, hstate, hrest⟩ := bind_ret_peel _ _ _ hloop
      obtain ⟨a, ha, hg⟩ := bind_ret_peel _ _ _ hstate
      obtain ⟨next, hnexteq, hg⟩ := bind_ret_peel _ _ _ hg
      obtain ⟨next1, hnext1eq, hg⟩ := bind_ret_peel _ _ _ hg
      obtain ⟨cap1tuple, hc1eq, hg⟩ := bind_ret_peel _ _ _ hg
      obtain ⟨idx1, hidxt, hidxt'⟩ := bind_ret_peel _ _ _ hg
      obtain ⟨cap1, table1, used1, count1⟩ := cap1tuple
      have hst : state = ControlFlow.cont (cap1, table1, used1, count1, next1, idx1) := by
        have h := hidxt'; simp only [Result.ok.injEq] at h
        exact h.symm
      subst hst
      -- lengths
      have hnext_len : next.len.val = 1 := by
        have := push_len a (alloc.vec.Vec.new Std.I64) next hnexteq
        simpa using this
      -- idx1.val = idx.val + 1
      have hidx1 : (idx1 : ℕ) = (idx : ℕ) + 1 := by
        have := UScalar_add_one_val idx idx1 hidxt
        exact this
      -- next1 length bound: ≤ 1 + prev.len ≤ 1 + idx.val = idx1.val
      have hnext1_len : next1.len.val ≤ (idx1 : ℕ) := by
        have hle := loop1_loop0_len_le prev a (prev.len.val) next 0#usize next1
          (by simp) hnext1eq
        -- hle : next1.len ≤ next.len + prev.len ≤ 1 + idx.val
        omega
      -- idx1.val ≤ n
      have hidx1_le : (idx1 : ℕ) ≤ n := by omega
      -- remaining iterations for recursive call
      have hrem1 : n - (idx1 : ℕ) = k := by omega
      -- IH applied to recursive state
      have hih := ih (idx := idx1) (prev := next1) n cap1 table1 used1 count1
        hrem1 hnext1_len hn hidx1_le hrest
      -- count1 bound from insert_count_bound
      have hcount1 : count1.val ≤ count.val + (idx : ℕ) + 1 := by
        have hb := insert_count_bound next1 (next1.len.val) cap table used count
          0#usize (cap1, table1, used1, count1) (by simp) hc1eq
        -- hb : count1 ≤ count + (len next1 - 0) = count + len next1
        have hb' : (count1 : ℤ) ≤ (count : ℤ) + (next1.len.val : ℤ) := by
          simpa using hb
        have hcast : (next1.len.val : ℤ) ≤ ((idx : ℕ) + 1 : ℕ) := by
          have : (next1.len.val : ℤ) ≤ ((idx1 : ℕ) : ℤ) := by exact_mod_cast hnext1_len
          rw [hidx1] at this; push_cast at this; exact this
        have : (next1.len.val : ℤ) ≤ ((idx : ℕ) : ℤ) + 1 := by push_cast at hcast ⊢; omega
        have : (count1 : ℤ) ≤ (count : ℤ) + ((idx : ℕ) : ℤ) + 1 := by omega
        exact_mod_cast this
      -- combine with IH and numSubarrays recurrence
      have hns : numSubarrays (idx1 : ℕ) = numSubarrays ((idx : ℕ) + 1) := by
        rw [hidx1]
      have hnsr : numSubarrays ((idx : ℕ) + 1)
          = numSubarrays (idx : ℕ) + (idx : ℕ) + 1 := numSubarrays_succ (idx : ℕ)
      -- hih : r + numSubarrays idx1 ≤ count1 + numSubarrays n
      omega

  /-- Whenever the function returns a result r, r <= len(arr) * (len(arr) + 1) / 2,
    the number of non-empty contiguous subarrays of arr.
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000. All indices are 0-based. -/
  theorem spec_4
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000) :
      ∀ r : Std.I64,
        subarray_bitwise_o_rs arr = ok r →
          r.val ≤ ((numSubarrays arr.val.length : ℕ) : ℤ) := by
    intro r hloop
    -- Unfold the outer definition to expose the `loop1` call through a bind.
    rw [subarray_bitwise_o_rs] at hloop
    -- Peel the `let table ← loop0 ...` bind to recover the concrete table.
    obtain ⟨table, htable, hloop⟩ := bind_ret_peel _ _ _ hloop
    -- The initial call is loop1 arr 8#usize table 0#usize 0#i64 (new) 0#usize.
    have hbound := loop1_bound arr r (arr.val.length - (0#usize : Std.Usize).val)
      arr.val.length (8#usize) table (0#usize) (0#i64)
      (alloc.vec.Vec.new Std.I64) (0#usize) (by simp) (by simp) rfl (by simp) hloop
    -- hbound : r + numSubarrays 0 ≤ 0 + numSubarrays (len arr)
    have h0 : numSubarrays ((0#usize : Std.Usize).val) = 0 := rfl
    have hi64 : ((0#i64 : Std.I64) : ℤ) = 0 := rfl
    rw [h0, hi64] at hbound
    simpa using hbound

  /-- Whenever the function returns a result r, r <= 31 * len(arr).
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000. All indices are 0-based. -/
  theorem spec_5
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000) :
      ∀ r : Std.I64,
        subarray_bitwise_o_rs arr = ok r → r.val ≤ 31 * (arr.val.length : ℤ) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hlen_upper : arr.val.length ≤ 50000)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000), ∀ r : Std.I64,
          subarray_bitwise_o_rs arr = ok r → r.val ≤ 31 * (arr.val.length : ℤ)) := by
    sorry

  /-- Whenever the function returns a result r, r = len(arr) * (len(arr) + 1) / 2.
    Preconditions: len(arr) >= 1, for every i with 0 <= i < len(arr), 0 < arr[i] <= 1000000000, and for every i,j with 0 <= i < j < len(arr), (arr[i] AND arr[j]) = 0 using bitwise AND. All indices are 0-based. -/
  theorem spec_6
      (arr : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hpositive : ∀ (i : ℕ) (h : i < arr.val.length),
        0 < (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
      (hdisjoint : ∀ (i j : ℕ) (hij : i < j) (hj : j < arr.val.length),
        band (arr.val[i]).val (arr.val[j]).val = 0) :
      ∀ r : Std.I64,
        subarray_bitwise_o_rs arr = ok r →
          r.val = ((numSubarrays arr.val.length : ℕ) : ℤ) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (arr : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hpositive : ∀ (i : ℕ) (h : i < arr.val.length),
          0 < (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
        (hdisjoint : ∀ (i j : ℕ) (hij : i < j) (hj : j < arr.val.length),
          band (arr.val[i]).val (arr.val[j]).val = 0), ∀ r : Std.I64,
          subarray_bitwise_o_rs arr = ok r →
            r.val = ((numSubarrays arr.val.length : ℕ) : ℤ)) := by
    sorry

  /-- If the function returns result r on arr and result q on rev, then r = q.
    Preconditions: len(arr) is an integer with 1 <= len(arr) <= 50000, and for every i with 0 <= i < len(arr), 0 <= arr[i] <= 1000000000. Let rev be the slice with len(rev) = len(arr) and rev[i] = arr[len(arr)-1-i] for every 0 <= i < len(arr). All indices are 0-based. -/
  theorem spec_7
      (arr rev : Slice Std.I64)
      (hlen_lower : 1 ≤ arr.val.length)
      (hlen_upper : arr.val.length ≤ 50000)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
      (hrev : rev.val = arr.val.reverse) :
      ∀ r q : Std.I64,
        subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs rev = ok q → r = q := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (arr rev : Slice Std.I64)
        (hlen_lower : 1 ≤ arr.val.length)
        (hlen_upper : arr.val.length ≤ 50000)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
        (hrev : rev.val = arr.val.reverse), ∀ r q : Std.I64,
          subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs rev = ok q → r = q) := by
    sorry

  /-- If the function returns result r on arr and result q on b, then r <= q.
    Preconditions: arr and b are slices satisfying the input constraints: 1 <= len(arr) <= 50000, 1 <= len(b) <= 50000, all entries are between 0 and 1000000000 inclusive, and all indices are 0-based. In addition, there exists an integer s with 0 <= s and s + len(arr) <= len(b) such that for every i with 0 <= i < len(arr), arr[i] = b[s+i]. -/
  theorem spec_8
      (arr b : Slice Std.I64)
      (harr_lower : 1 ≤ arr.val.length)
      (harr_upper : arr.val.length ≤ 50000)
      (harr_entries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
      (hb_lower : 1 ≤ b.val.length)
      (hb_upper : b.val.length ≤ 50000)
      (hb_entries : ∀ (i : ℕ) (h : i < b.val.length),
        0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 1000000000)
      (hembed : ∃ s : ℕ,
        s + arr.val.length ≤ b.val.length ∧
          ∀ (i : ℕ) (h : i < arr.val.length), entry arr.val i = entry b.val (s + i)) :
      ∀ r q : Std.I64,
        subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs b = ok q →
          r.val ≤ q.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (arr b : Slice Std.I64)
        (harr_lower : 1 ≤ arr.val.length)
        (harr_upper : arr.val.length ≤ 50000)
        (harr_entries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
        (hb_lower : 1 ≤ b.val.length)
        (hb_upper : b.val.length ≤ 50000)
        (hb_entries : ∀ (i : ℕ) (h : i < b.val.length),
          0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 1000000000)
        (hembed : ∃ s : ℕ,
          s + arr.val.length ≤ b.val.length ∧
            ∀ (i : ℕ) (h : i < arr.val.length), entry arr.val i = entry b.val (s + i)), ∀ r q : Std.I64,
          subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs b = ok q →
            r.val ≤ q.val) := by
    sorry

  /-- If the function returns result r on arr and result q on arr2, then r = q.
    Preconditions: arr satisfies len(arr) <= 49999 and all original entry bounds 0 <= arr[i] <= 1000000000 for 0 <= i < len(arr). Let n = len(arr). Let arr2 be a slice with len(arr2) = n+1 for which there exists an integer k with 0 <= k < n such that arr2[i] = arr[i] for 0 <= i <= k, arr2[k+1] = arr[k], and arr2[i] = arr[i-1] for k+2 <= i <= n. All indices are 0-based. -/
  theorem spec_9
      (arr arr2 : Slice Std.I64)
      (hlen : arr.val.length ≤ 49999)
      (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
        0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
      (hlen2 : arr2.val.length = arr.val.length + 1)
      (hinsert : ∃ k : ℕ,
        k < arr.val.length ∧
          (∀ (i : ℕ) (h : i ≤ k), entry arr2.val i = entry arr.val i) ∧
          entry arr2.val (k + 1) = entry arr.val k ∧
          (∀ (i : ℕ) (h₁ : k + 2 ≤ i) (h₂ : i ≤ arr.val.length),
            entry arr2.val i = entry arr.val (i - 1))) :
      ∀ r q : Std.I64,
        subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs arr2 = ok q → r = q := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (arr arr2 : Slice Std.I64)
        (hlen : arr.val.length ≤ 49999)
        (hentries : ∀ (i : ℕ) (h : i < arr.val.length),
          0 ≤ (arr.val[i]).val ∧ (arr.val[i]).val ≤ 1000000000)
        (hlen2 : arr2.val.length = arr.val.length + 1)
        (hinsert : ∃ k : ℕ,
          k < arr.val.length ∧
            (∀ (i : ℕ) (h : i ≤ k), entry arr2.val i = entry arr.val i) ∧
            entry arr2.val (k + 1) = entry arr.val k ∧
            (∀ (i : ℕ) (h₁ : k + 2 ≤ i) (h₂ : i ≤ arr.val.length),
              entry arr2.val i = entry arr.val (i - 1))), ∀ r q : Std.I64,
          subarray_bitwise_o_rs arr = ok r → subarray_bitwise_o_rs arr2 = ok q → r = q) := by
    sorry

  end AegisSpec.SubarrayBitwiseORs
