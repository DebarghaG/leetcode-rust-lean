import Aegis.AssignBikes.Code.Funs

/-
Proof of `spec_2` (campus-bikes).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.AssignBikes.LengthHelpers

/-!
# Length lemmas for `assign_bikes`
-/

open Aeneas Aeneas.Std Result Data.Coinductive

namespace Aegis.AssignBikes

/-- Length increases by one after a successful push. -/
theorem push_length {α : Type} (x : α) (v : alloc.vec.Vec α) :
    ∀ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w →
      w.val.length = v.val.length + 1 := by
  intro w hw
  unfold alloc.vec.Vec.push at hw
  simp only at hw
  split at hw
  · rename_i hcond
    have heq := ok_injective hw
    rw [← heq, alloc.vec.Vec.from_val, List.length_concat]
  · exact absurd hw (by simp)

/-- Loop unfolding equation. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    loop body s =
      body s >>= (fun r =>
        match r with
          | ControlFlow.cont x => loop body x
          | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop]
  rfl

/-- If a bind succeeds, the first computation succeeded with some `ok t` and the
    continuation sends `t` to the result. -/
theorem bind_ok {R S : Type} (c : Result R) (f : R → Result S)
    (r : S) (h : (c >>= f) = ok r) : ∃ t, c = ok t ∧ f t = ok r := by
  revert h
  induction c using Result.cases with
  | ret t =>
    intro h
    have h2 : f t = ok r := by simpa using h
    exact ⟨t, rfl, h2⟩
  | vis i k =>
    intro h
    rw [bind_tc_vis] at h
    exact absurd h vis_not_ok
  | div =>
    intro h
    rw [bind_tc_div] at h
    exact absurd h div_not_ok

/-- Value of the monadic UScalar addition `i + 1`, given no wraparound past the
    universe size bound. -/
theorem usAdd_one_val {i : Std.Usize} (i1 : UScalar UScalarTy.Usize)
    (hbound : (i.val + 1 : Nat) < 2 ^ UScalarTy.Usize.numBits)
    (hi : (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok i1) :
    i1.val = i.val + 1 := by
  have hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) =
      UScalar.add i (1#usize) := rfl
  rw [hadd] at hi
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at hi
  simp only [UScalar.check_bounds] at hi
  have hcond : (decide ((i.val + (1#usize : UScalar UScalarTy.Usize).val) < 2 ^ UScalarTy.Usize.numBits) = true) := by
    rw [Bool.decide_iff]; exact hbound
  rw [dif_pos hcond] at hi
  have hval := ok_injective hi
  rw [← hval]
  rfl

/-- Length lemma for loop6: it pushes `n - i` times. -/
theorem loop6_length {n : Std.Usize} (hn : n.val ≤ 1000) :
    ∀ (k : Nat) (i : Std.Usize) (used_w : alloc.vec.Vec Bool)
      (ans : alloc.vec.Vec Std.I64) (uw : alloc.vec.Vec Bool) (ans' : alloc.vec.Vec Std.I64),
      n - i = k → assign_bikes_loop6 n i used_w ans = ok (uw, ans') →
      ans'.val.length = ans.val.length + (n - i) := by
  intro k
  induction k with
  | zero =>
    intro i used_w ans uw ans' hnk h
    -- n - i = 0 means i ≥ n, loop terminates immediately
    unfold assign_bikes_loop6 at h
    rw [loop_unfold] at h
    simp only [assign_bikes_loop6.body] at h
    have hnot : ¬ (i < n) := by
      intro hlt
      have : (↑i : Nat) < ↑n := by exact_mod_cast hlt
      omega
    rw [if_neg hnot] at h
    simp at h
    obtain ⟨huw, hans⟩ := h
    subst hans
    simp [hnk]
  | succ k ih =>
    intro i used_w ans uw ans' hnk h
    -- n - i = k+1 > 0 means i < n, one push then recurse at i+1
    have hlt : i < n := by
      have : (↑i : Nat) < ↑n := by omega
      exact_mod_cast this
    -- body reduces to ok (cont ...) since i < n
    -- unfold one iteration of loop6
    unfold assign_bikes_loop6 at h
    rw [loop_unfold] at h
    -- peel the outer bind: the whole do-block is the first computation
    obtain ⟨t, hc, hmatch⟩ := bind_ok
      (assign_bikes_loop6.body n i used_w ans) _ (uw, ans') h
    -- t must be a cont; otherwise loop diverges. We get the cont equation from hmatch.
    -- Now peel the three inner binds of hc.  The body reduces since i < n.
    simp only [assign_bikes_loop6.body, if_pos hlt] at hc
    obtain ⟨uw1, hw, hwmatch⟩ := bind_ok (used_w.push false) _ _ hc
    obtain ⟨ans1, ha, hamatch⟩ := bind_ok (ans.push (-1)#i64) _ _ hwmatch
    obtain ⟨i1, hi, hcont⟩ := bind_ok (i + 1#usize : Result Std.Usize) _ _ hamatch
    -- hcont : ok (cont (i1, uw1, ans1)) = ok (cont (i+1, ...)) via match
    -- determine t = cont (i1, uw1, ans1)
    have ht : t = ControlFlow.cont (i1, uw1, ans1) := by
      have := ok_injective hcont
      simpa using this.symm
    -- hmatch gives the recursion equation: loop at (i1,uw1,ans1) = ok (uw, ans')
    rw [ht] at hmatch
    simp only at hmatch
    -- hmatch : assign_bikes_loop6 n i1 used_w1 ans1 = ok (uw, ans')
    -- apply ih at i1, with base vectors the pushed values uw1, ans1
    -- determine i1.val = i.val + 1 from the monadic add equation
    have hi1 : (i1.val : Nat) = i.val + 1 :=
      usAdd_one_val i1 (by
        have hib : (i.val : Nat) < 1000 := by omega
        have hbig : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
          have hb : (System.Platform.numBits = 32 ∨ System.Platform.numBits = 64) :=
            (System.Platform.getNumBits ()).property
          have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          rw [heq]
          rcases hb with h | h <;> rw [h] <;> norm_num
        omega) hi
    have ha1 : ans1.val.length = ans.val.length + 1 := push_length (-1)#i64 ans ans1 ha
    have hni1 : (n : Nat) - (↑i1 : Nat) = k := by omega
    have hrec := ih i1 uw1 ans1 uw ans' hni1 hmatch
    -- hrec : ans'.length = ans1.length + (n - i1)
    rw [ha1] at hrec
    -- goal: ans'.length = ans.length + (n - i)
    have hni : (n : Nat) - (↑i : Nat) = k + 1 := by omega
    rw [hni]
    omega

/-- Length lemma for loop6: it pushes `n - i` times. -/
theorem loop6_length' {n : Std.Usize} (hn : n.val ≤ 1000) (i : Std.Usize)
    (used_w : alloc.vec.Vec Bool) (ans : alloc.vec.Vec Std.I64) (uw : alloc.vec.Vec Bool)
    (ans' : alloc.vec.Vec Std.I64)
    (h : assign_bikes_loop6 n i used_w ans = ok (uw, ans')) :
    ans'.val.length = ans.val.length + (n - i) := by
  exact loop6_length hn (n - i) i used_w ans uw ans' rfl h

/-- The back function of a successful `index_mut` on a Usize index produces a
    slice whose content is `v.setAtNat i o`; this is the in-place mutation. -/
theorem index_mut_back_slice {T : Type} (v : alloc.vec.Vec T) (i : Std.Usize)
    (o : T) (p3 : T × (T → alloc.vec.Vec T))
    (hc : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice T) v i = ok p3) :
    (p3.2 o).slice = v.slice.setAtNat (↑i) o := by
  have h1 := hc
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize] at h1
  revert h1
  induction (v.slice.index_usize i) using Result.cases with
  | ret x =>
    intro h1
    rw [bind_tc_ok] at h1
    rw [bind_tc_ok] at h1
    have h4 := ok_injective (by simpa using h1)
    have hp3 : p3 = (x, fun o' => { slice := v.slice.set i o' }) :=
      ok_injective (show ok p3 = ok (x, fun o' => { slice := v.slice.set i o' })
        from h4.symm)
    rw [hp3]
    rfl
  | vis j k =>
    intro h1
    rw [bind_tc_vis] at h1
    rw [bind_tc_vis] at h1
    exact absurd h1 vis_not_ok
  | div =>
    intro h1
    rw [bind_tc_div] at h1
    rw [bind_tc_div] at h1
    exact absurd h1 div_not_ok

/-- Length is preserved by loop8: it only reads and mutates in place. -/
theorem loop8_length {total : Std.Usize} :
    ∀ (k : Nat) (k' : Std.Usize) (ordered : alloc.vec.Vec Std.I64)
      (m_i : Std.I64) (used_w : alloc.vec.Vec Bool) (used_b : alloc.vec.Vec Bool)
      (ans : alloc.vec.Vec Std.I64) (ans' : alloc.vec.Vec Std.I64),
      total - k' = k →
      assign_bikes_loop8 total k' ordered m_i used_w used_b ans = ok ans' →
      ans'.val.length = ans.val.length := by
  intro k
  induction k with
  | zero =>
    intro k' ordered m_i used_w used_b ans ans' hnk h
    unfold assign_bikes_loop8 at h
    rw [loop_unfold] at h
    simp only [assign_bikes_loop8.body] at h
    have hnot : ¬ (k' < total) := by
      intro hlt
      have : (↑k' : Nat) < ↑total := by exact_mod_cast hlt
      omega
    rw [if_neg hnot] at h
    -- h : ok (done ans) >>= match = ok ans'
    have hans : ans' = ans := ok_injective (by simpa using h.symm)
    rw [hans]
  | succ k ih =>
    intro k' ordered m_i used_w used_b ans ans' hnk h
    have hlt : k' < total := by
      have : (↑k' : Nat) < ↑total := by omega
      exact_mod_cast this
    unfold assign_bikes_loop8 at h
    rw [loop_unfold] at h
    simp only at h
    -- peel the outer bind: body k' ... >>= match = ok ans'
    obtain ⟨t, hc, hmatch⟩ := bind_ok
      (assign_bikes_loop8.body total ordered m_i k' used_w used_b ans) _ ans' h
    -- reduce the body since k' < total
    simp only [assign_bikes_loop8.body, if_pos hlt] at hc
    -- peel the sequential binds of the then-branch.  The data values are
    -- unimportant for length; only the final `ans1` matters.
    obtain ⟨v1, hc1, hm1⟩ := bind_ok _ _ _ hc
    obtain ⟨wi, hc2, hm2⟩ := bind_ok _ _ _ hm1
    obtain ⟨bi, hc3, hm3⟩ := bind_ok _ _ _ hm2
    obtain ⟨w, hc4, hm4⟩ := bind_ok _ _ _ hm3
    obtain ⟨b, hc5, hm5⟩ := bind_ok _ _ _ hm4
    obtain ⟨b1, hc6, hm6⟩ := bind_ok _ _ _ hm5
    -- hm6 : (if b1 = false then MUTCHAIN else ok (used_w, used_b, ans)) >>= contfn
    --       = ok t
    -- split on `b1`
    split at hm6
    · -- b1 = false: MUTCHAIN = do b2 ← index used_b b; if b2 = false then mut
    -- else ok (used_w, used_b, ans).  First peel the whole MUTCHAIN off the
    -- continuation bind, then peel the `b2 ← index used_b b` read inside it.
      obtain ⟨inner, hc7, hm7⟩ := bind_ok _ _ _ hm6
      -- inner : the triple from MUTCHAIN ; re-parse hc7 as index >>= cont.
      obtain ⟨b2read, hc7', hm7'⟩ :=
        bind_ok (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          used_b b) _ inner hc7
      -- hm7' : (if b2read = false then mut-chain else ok (used_w, used_b, ans))
      --          = ok inner
      split at hm7'
      · -- b2 = false: the mutation chain.  Peel the three `index_mut` reads.
        obtain ⟨p1, hc1, hm1⟩ :=
          bind_ok (alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice Bool) used_w w) _ inner hm7'
        obtain ⟨p2, hc2, hm2⟩ :=
          bind_ok (alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice Bool) used_b b) _ inner hm1
        obtain ⟨p3, hc3, hm3⟩ :=
          bind_ok (alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice Std.I64) ans w) _ inner hm2
        -- hm3 : ok (p1.2 true, p2.2 true, p3.2 bi) = inner
        have hinner : inner = (p1.2 true, p2.2 true, p3.2 bi) := ok_injective hm3.symm
        obtain ⟨k1, hc8, hmcont⟩ := bind_ok _ _ _ hm7
        have ht : t = ControlFlow.cont (k1, inner.1, inner.2.1, inner.2.2) :=
          (ok_injective hmcont).symm
        have hlen : (inner.2.2).val.length = ans.val.length := by
          show (inner.2.2).slice.length = ans.slice.length
          have heq : (inner.2.2).slice = ans.slice.setAtNat (↑w) bi := by
            rw [hinner]
            exact index_mut_back_slice ans w bi p3 hc3
          rw [heq, Slice.setAtNat_length]
        have hk1 : (k1.val : Nat) = k'.val + 1 := by
          have hbig : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
            have hb : (System.Platform.numBits = 32 ∨ System.Platform.numBits = 64) :=
              (System.Platform.getNumBits ()).property
            have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
            rw [heq]
            rcases hb with h | h <;> rw [h] <;> norm_num
          have htot : (total.val : Nat) < 2 ^ UScalarTy.Usize.numBits :=
            UScalar.hmax total
          have hle : (k'.val : Nat) + 1 ≤ total.val := by
            have hlt' : (k'.val : Nat) < total.val := by exact_mod_cast hlt
            omega
          exact usAdd_one_val k1 (by omega) hc8
        rw [ht] at hmatch
        simp only at hmatch
        have hrec := ih k1 ordered m_i inner.1 inner.2.1 inner.2.2 ans' (by omega) hmatch
        omega
      · -- b2 = true: ok (used_w, used_b, ans)
        have hinner : inner = (used_w, used_b, ans) := ok_injective hm7'.symm
        have hlen : (inner.2.2).val.length = ans.val.length := by
          rw [hinner]
        obtain ⟨k1, hc8, hmcont⟩ := bind_ok _ _ _ hm7
        have ht : t = ControlFlow.cont (k1, inner.1, inner.2.1, inner.2.2) :=
          (ok_injective hmcont).symm
        have hk1 : (k1.val : Nat) = k'.val + 1 := by
          have hbig : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
            have hb : (System.Platform.numBits = 32 ∨ System.Platform.numBits = 64) :=
              (System.Platform.getNumBits ()).property
            have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
            rw [heq]
            rcases hb with h | h <;> rw [h] <;> norm_num
          have htot : (total.val : Nat) < 2 ^ UScalarTy.Usize.numBits :=
            UScalar.hmax total
          have hle : (k'.val : Nat) + 1 ≤ total.val := by
            have hlt' : (k'.val : Nat) < total.val := by exact_mod_cast hlt
            omega
          exact usAdd_one_val k1 (by omega) hc8
        rw [ht] at hmatch
        simp only at hmatch
        have hrec := ih k1 ordered m_i inner.1 inner.2.1 inner.2.2 ans' (by omega) hmatch
        omega
    · -- b1 = true: inner = ok (used_w, used_b, ans)
      obtain ⟨triple, hc7, hm7⟩ := bind_ok _ _ _ hm6
      -- hc7 : (used_w, used_b, ans) = triple
      obtain ⟨used_w1, used_b1, ans1⟩ := triple
      have ha : ans1 = ans := by
        have h := ok_injective hc7
        have := congrArg (fun p => p.2.2) h
        simpa using this.symm
      obtain ⟨k1, hc8, hmcont⟩ := bind_ok _ _ _ hm7
      have ht : t = ControlFlow.cont (k1, used_w1, used_b1, ans1) := by
        have := ok_injective hmcont
        simpa using this.symm
      have hlen : ans1.val.length = ans.val.length := by
        rw [ha]
      have hk1 : (k1.val : Nat) = k'.val + 1 := by
        have hbig : (1001 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
          have hb : (System.Platform.numBits = 32 ∨ System.Platform.numBits = 64) :=
            (System.Platform.getNumBits ()).property
          have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
          rw [heq]
          rcases hb with h | h <;> rw [h] <;> norm_num
        have htot : (total.val : Nat) < 2 ^ UScalarTy.Usize.numBits :=
          UScalar.hmax total
        have hle : (k'.val : Nat) + 1 ≤ total.val := by
          have hlt' : (k'.val : Nat) < total.val := by exact_mod_cast hlt
          omega
        exact usAdd_one_val k1 (by omega) hc8
      rw [ht] at hmatch
      simp only at hmatch
      have hrec := ih k1 ordered m_i used_w1 used_b1 ans1 ans' (by omega) hmatch
      omega

/-- Length is preserved by loop8 (wrapper). -/
theorem loop8_length' {total : Std.Usize} (k' : Std.Usize)
    (ordered : alloc.vec.Vec Std.I64) (m_i : Std.I64)
    (used_w : alloc.vec.Vec Bool) (used_b : alloc.vec.Vec Bool)
    (ans : alloc.vec.Vec Std.I64) (ans' : alloc.vec.Vec Std.I64)
    (h : assign_bikes_loop8 total k' ordered m_i used_w used_b ans = ok ans') :
    ans'.val.length = ans.val.length := by
  exact loop8_length (total - k') k' ordered m_i used_w used_b ans ans' rfl h

/-- The final result of `assign_bikes` has length `len(workers)`. -/
theorem assign_bikes_length {workers bikes : Slice (alloc.vec.Vec Std.I64)}
    (hnle : (Slice.len workers).val ≤ 1000)
    (r : alloc.vec.Vec Std.I64) (hr : assign_bikes workers bikes = ok r) :
    r.val.length = workers.val.length := by
  -- Abbreviations
  set n : Std.Usize := Slice.len workers with hn
  set m : Std.Usize := Slice.len bikes with hm
  -- n.val = workers.val.length
  have hnw : n.val = workers.val.length := rfl
  -- Step through the sequential binds of the main body.
  simp only [assign_bikes] at hr
  -- Extract each successful read/mutation.  The values maxd, bucket_count, freq,
  -- freq1, pos, ordered, m_i are all irrelevant for the length of the final ans.
  -- We only care that loop6's `ans` has length n and loop8 preserves it.
  -- Peel binds until we reach loop6.
  -- Peel the ten leading sequential binds (total, maxd, i, bucket_count, freq,
  -- freq1, pos, ordered, m_i, ordered1), discarding the extracted values.
  obtain ⟨_, _, hr0⟩ := bind_ok _ _ _ hr
  obtain ⟨_, _, hr1⟩ := bind_ok _ _ _ hr0
  obtain ⟨_, _, hr2⟩ := bind_ok _ _ _ hr1
  obtain ⟨_, _, hr3⟩ := bind_ok _ _ _ hr2
  obtain ⟨_, _, hr4⟩ := bind_ok _ _ _ hr3
  obtain ⟨_, _, hr5⟩ := bind_ok _ _ _ hr4
  obtain ⟨pos, _, hr6⟩ := bind_ok _ _ _ hr5
  obtain ⟨ordered, _, hr7⟩ := bind_ok _ _ _ hr6
  obtain ⟨m_i, _, hr8⟩ := bind_ok _ _ _ hr7
  obtain ⟨ordered1, _, hr9⟩ := bind_ok _ _ _ hr8
  -- hr9 : (loop6 >>= fun (used_w, ans) => loop7 >>= fun used_b => loop8 ...) = ok r
  obtain ⟨t, hc10, hr10⟩ := bind_ok _ _ _ hr9
  obtain ⟨used_w, ans⟩ := t
  obtain ⟨used_b, hc11, hr11⟩ := bind_ok _ _ _ hr10
  -- hr11 : loop8 total 0 ordered1 m_i used_w used_b ans = ok r
  -- hr9 : assign_bikes_loop8 total 0 ordered1 m_i used_w used_b ans = ok r
  -- Determine total = n * m, but we only need that loop6 gives ans length n.
  -- loop6 is called on `(n, 0, new Bool, new I64)`, giving (used_w, ans) with
  -- ans.length = 0 + (n - 0) = n.
  have hlen6 : ans.val.length = n.val := by
    have := loop6_length' hnle (0#usize) (alloc.vec.Vec.new Bool)
      (alloc.vec.Vec.new Std.I64) used_w ans hc10
    rw [hnw] at this
    -- this : ans.length = (new).length + (n - 0)
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    have hzero : ((0#usize : Std.Usize).val) = 0 := rfl
    rw [hnew, hzero, Nat.sub_zero] at this
    omega
  -- loop8 preserves length
  have hlen8 := loop8_length' (0#usize) ordered1 m_i used_w used_b ans r hr11
  rw [hlen8, hlen6, hnw]

end Aegis.AssignBikes

end -- Aegis.AssignBikes.LengthHelpers

/-!
# Specifications of `Aegis.AssignBikes.assign_bikes`

LeetCode problem `campus-bikes`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.AssignBikes

  open Aegis.AssignBikes

  def pt (s : Slice (alloc.vec.Vec I64)) (i : Nat) : alloc.vec.Vec I64 :=
    s.val.getD i (alloc.vec.Vec.new I64)

  def ptc (v : alloc.vec.Vec I64) (k : Nat) : ℤ := (v.val.getD k 0#i64).val

  def comp (s : Slice (alloc.vec.Vec I64)) (i : Nat) (k : Nat) : ℤ := ptc (pt s i) k

  def ent (r : alloc.vec.Vec I64) (i : Nat) : ℤ := (r.val.getD i 0#i64).val

  def entNat (r : alloc.vec.Vec I64) (i : Nat) : Nat := (ent r i).toNat

  def D (workers bikes : Slice (alloc.vec.Vec I64)) (i j : Nat) : ℤ :=
    |comp workers i 0 - comp bikes j 0| + |comp workers i 1 - comp bikes j 1|

  def keyLt (dist : Nat → Nat → ℤ) (p q : Nat × Nat) : Prop :=
    dist p.1 p.2 < dist q.1 q.2 ∨
      (dist p.1 p.2 = dist q.1 q.2 ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

  instance instDecidableKeyLt (dist : Nat → Nat → ℤ) (p q : Nat × Nat) :
      Decidable (keyLt dist p q) := by
    unfold keyLt
    infer_instance

  def keyLt2 (dist : Nat → Nat → ℤ) (p q : Nat × Nat) : Prop :=
    dist p.1 p.2 < dist q.1 q.2 ∨ (dist p.1 p.2 = dist q.1 q.2 ∧ p.2 < q.2)

  instance instDecidableKeyLt2 (dist : Nat → Nat → ℤ) (p q : Nat × Nat) :
      Decidable (keyLt2 dist p q) := by
    unfold keyLt2
    infer_instance

  def bestOf (dist : Nat → Nat → ℤ) (l : List (Nat × Nat)) : Option (Nat × Nat) :=
    l.foldl
      (fun acc p =>
        match acc with
        | none => some p
        | some q => if keyLt dist p q then some p else some q)
      none

  def allPairs (n m : Nat) : List (Nat × Nat) :=
    (List.range n).flatMap (fun i => (List.range m).map (fun j => (i, j)))

  def greedyAux (dist : Nat → Nat → ℤ) : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, _ => []
    | fuel + 1, l =>
      match bestOf dist l with
      | none => []
      | some p =>
        p :: greedyAux dist fuel (l.filter (fun q => decide (q.1 ≠ p.1) && decide (q.2 ≠ p.2)))

  def greedy (dist : Nat → Nat → ℤ) (n m : Nat) : List (Nat × Nat) :=
    greedyAux dist n (allPairs n m)

  def order (workers bikes : Slice (alloc.vec.Vec I64)) : List Nat :=
    (greedy (D workers bikes) workers.val.length bikes.val.length).map (fun p => p.1)

  def before : List Nat → Nat → Nat → Prop
    | [], _, _ => False
    | x :: xs, a, b => (x = a ∧ b ∈ xs) ∨ (x ≠ a ∧ before xs a b)

  instance instDecidableBefore (l : List Nat) (a b : Nat) : Decidable (before l a b) := by
    induction l with
    | nil => exact isFalse (fun h => h)
    | cons x xs ih =>
      show Decidable ((x = a ∧ b ∈ xs) ∨ (x ≠ a ∧ before xs a b))
      infer_instance

  structure Pre (workers bikes : Slice (alloc.vec.Vec I64)) : Prop where

    n_pos : 1 ≤ workers.val.length

    n_le_m : workers.val.length ≤ bikes.val.length

    m_le : bikes.val.length ≤ 1000

    w_len : ∀ i : Nat, i < workers.val.length → (pt workers i).val.length = 2

    b_len : ∀ j : Nat, j < bikes.val.length → (pt bikes j).val.length = 2

    w_bnd : ∀ i k : Nat, i < workers.val.length → k < 2 →
      0 ≤ comp workers i k ∧ comp workers i k ≤ 1000

    b_bnd : ∀ j k : Nat, j < bikes.val.length → k < 2 →
      0 ≤ comp bikes j k ∧ comp bikes j k ≤ 1000

    w_distinct : ∀ i i' : Nat, i < workers.val.length → i' < workers.val.length → i ≠ i' →
      (comp workers i 0, comp workers i 1) ≠ (comp workers i' 0, comp workers i' 1)

    b_distinct : ∀ j j' : Nat, j < bikes.val.length → j' < bikes.val.length → j ≠ j' →
      (comp bikes j 0, comp bikes j 1) ≠ (comp bikes j' 0, comp bikes j' 1)

  /-- Whenever assign_bikes(workers, bikes) returns a result r, let n = len(workers), m = len(bikes), and for 0 <= i < n and 0 <= j < m define D(i,j) = |workers[i][0] - bikes[j][0]| + |workers[i][1] - bikes[j][1]|. Start with U = {0,...,n-1} and V = {0,...,m-1}. For k = 0,1,...,n-1, choose the unique pair (i_k,j_k) in U x V for which the triple (D(i_k,j_k), i_k, j_k) is lexicographically smallest among all pairs in U x V; set r[i_k] = j_k; then remove i_k from U and j_k from V. The returned array r has exactly these entries, indexed by worker index (0-based).
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] is a vector of length 2; every coordinate is an integer with 0 <= coordinate <= 1000; the worker points workers[0],...,workers[n-1] are pairwise distinct and the bike points bikes[0],...,bikes[m-1] are pairwise distinct. -/
  theorem spec_1 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ k : Nat, k < workers.val.length → ∀ p : Nat × Nat,
        (greedy (D workers bikes) workers.val.length bikes.val.length)[k]? = some p →
        ent r p.1 = (p.2 : ℤ) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ k : Nat, k < workers.val.length → ∀ p : Nat × Nat,
          (greedy (D workers bikes) workers.val.length bikes.val.length)[k]? = some p →
          ent r p.1 = (p.2 : ℤ)) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, len(r) = len(workers).
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_2 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      r.val.length = workers.val.length := by
    have hnle : (Slice.len workers).val ≤ 1000 := by
      have h1 : workers.val.length ≤ bikes.val.length := hpre.n_le_m
      have h2 : bikes.val.length ≤ 1000 := hpre.m_le
      have hnw : (Slice.len workers).val = workers.val.length := rfl
      have hnb : (Slice.len bikes).val = bikes.val.length := rfl
      omega
    exact assign_bikes_length hnle r hr

  theorem spec_2_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), r.val.length = workers.val.length) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, for every i with 0 <= i < len(workers), we have 0 <= r[i] < len(bikes).
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_3 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ i : Nat, i < workers.val.length →
        0 ≤ ent r i ∧ ent r i < (bikes.val.length : ℤ) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ i : Nat, i < workers.val.length →
          0 ≤ ent r i ∧ ent r i < (bikes.val.length : ℤ)) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, for all i,k with 0 <= i < k < len(workers), we have r[i] != r[k].
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_4 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ i k : Nat, i < k → k < workers.val.length → ent r i ≠ ent r k := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ i k : Nat, i < k → k < workers.val.length → ent r i ≠ ent r k) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, the set of values occurring in r is exactly {0,1,...,m-1}, where m = len(bikes); equivalently r is a permutation of all bike indices.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. Assume additionally n = m. -/
  theorem spec_5 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (h_eq : workers.val.length = bikes.val.length)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ b : ℤ, (∃ i : Nat, i < workers.val.length ∧ ent r i = b) ↔
        (0 ≤ b ∧ b < (bikes.val.length : ℤ)) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (h_eq : workers.val.length = bikes.val.length)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ b : ℤ, (∃ i : Nat, i < workers.val.length ∧ ent r i = b) ↔
          (0 ≤ b ∧ b < (bikes.val.length : ℤ))) := by
    sorry

  /-- Define D(i,j) = |workers[i][0] - bikes[j][0]| + |workers[i][1] - bikes[j][1]|. Let (i0,j0) be the unique pair with 0 <= i0 < len(workers) and 0 <= j0 < len(bikes) that lexicographically minimizes (D(i0,j0), i0, j0) over all worker-bike pairs. Whenever assign_bikes(workers, bikes) returns a result r, r[i0] = j0.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_6 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (i0 j0 : Nat) (hi0 : i0 < workers.val.length) (hj0 : j0 < bikes.val.length)
      (hmin : ∀ i j : Nat, i < workers.val.length → j < bikes.val.length →
        ¬ keyLt (D workers bikes) (i, j) (i0, j0))
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ent r i0 = (j0 : ℤ) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (i0 j0 : Nat) (hi0 : i0 < workers.val.length) (hj0 : j0 < bikes.val.length)
        (hmin : ∀ i j : Nat, i < workers.val.length → j < bikes.val.length →
          ¬ keyLt (D workers bikes) (i, j) (i0, j0))
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ent r i0 = (j0 : ℤ)) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, for every worker i with 0 <= i < len(workers) and every bike k with 0 <= k < len(bikes) such that k is not equal to r[t] for any t with 0 <= t < len(workers), we have D(i,r[i]) <= D(i,k), where D(i,j) = |workers[i][0] - bikes[j][0]| + |workers[i][1] - bikes[j][1]|.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_7 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ i k : Nat, i < workers.val.length → k < bikes.val.length →
        (∀ t : Nat, t < workers.val.length → ent r t ≠ (k : ℤ)) →
        D workers bikes i (entNat r i) ≤ D workers bikes i k := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ i k : Nat, i < workers.val.length → k < bikes.val.length →
          (∀ t : Nat, t < workers.val.length → ent r t ≠ (k : ℤ)) →
          D workers bikes i (entNat r i) ≤ D workers bikes i k) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns a result r, for every worker i with 0 <= i < len(workers) and every bike k with 0 <= k < len(bikes) such that k is not equal to r[t] for any t with 0 <= t < len(workers), if D(i,r[i]) = D(i,k), then r[i] < k, where D(i,j) = |workers[i][0] - bikes[j][0]| + |workers[i][1] - bikes[j][1]|.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_8 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ i k : Nat, i < workers.val.length → k < bikes.val.length →
        (∀ t : Nat, t < workers.val.length → ent r t ≠ (k : ℤ)) →
        D workers bikes i (entNat r i) = D workers bikes i k → ent r i < (k : ℤ) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ i k : Nat, i < workers.val.length → k < bikes.val.length →
          (∀ t : Nat, t < workers.val.length → ent r t ≠ (k : ℤ)) →
          D workers bikes i (entNat r i) = D workers bikes i k → ent r i < (k : ℤ)) := by
    sorry

  /-- Whenever assign_bikes(workers, bikes) returns r and assign_bikes(workers', bikes') returns r', we have r = r'.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] has length 2; every coordinate is in [0,1000]; worker positions are pairwise distinct and bike positions are pairwise distinct. Let a,b be integers and define workers'[i][0] = workers[i][0]+a, workers'[i][1] = workers[i][1]+b, bikes'[j][0] = bikes[j][0]+a, bikes'[j][1] = bikes[j][1]+b; assume workers' and bikes' also satisfy the same preconditions. -/
  theorem spec_9 (workers bikes workers' bikes' : Slice (alloc.vec.Vec I64))
      (hpre : Pre workers bikes) (hpre' : Pre workers' bikes') (a b : ℤ)
      (hlen_w : workers'.val.length = workers.val.length)
      (hlen_b : bikes'.val.length = bikes.val.length)
      (hx_w : ∀ i : Nat, i < workers.val.length → comp workers' i 0 = comp workers i 0 + a)
      (hy_w : ∀ i : Nat, i < workers.val.length → comp workers' i 1 = comp workers i 1 + b)
      (hx_b : ∀ j : Nat, j < bikes.val.length → comp bikes' j 0 = comp bikes j 0 + a)
      (hy_b : ∀ j : Nat, j < bikes.val.length → comp bikes' j 1 = comp bikes j 1 + b)
      (r r' : alloc.vec.Vec I64)
      (hr : assign_bikes workers bikes = ok r) (hr' : assign_bikes workers' bikes' = ok r') :
      r.val = r'.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (workers bikes workers' bikes' : Slice (alloc.vec.Vec I64))
        (hpre : Pre workers bikes) (hpre' : Pre workers' bikes') (a b : ℤ)
        (hlen_w : workers'.val.length = workers.val.length)
        (hlen_b : bikes'.val.length = bikes.val.length)
        (hx_w : ∀ i : Nat, i < workers.val.length → comp workers' i 0 = comp workers i 0 + a)
        (hy_w : ∀ i : Nat, i < workers.val.length → comp workers' i 1 = comp workers i 1 + b)
        (hx_b : ∀ j : Nat, j < bikes.val.length → comp bikes' j 0 = comp bikes j 0 + a)
        (hy_b : ∀ j : Nat, j < bikes.val.length → comp bikes' j 1 = comp bikes j 1 + b)
        (r r' : alloc.vec.Vec I64)
        (hr : assign_bikes workers bikes = ok r) (hr' : assign_bikes workers' bikes' = ok r'), r.val = r'.val) := by
    sorry

  /-- For every workers and bikes satisfying the preconditions, assign_bikes(workers, bikes) returns a result r; it does not fail, panic, overflow, or access an out-of-bounds index.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] is a vector of length 2; every coordinate is an integer with 0 <= coordinate <= 1000; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_10 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes) :
      ∃ r : alloc.vec.Vec I64, assign_bikes workers bikes = ok r := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes), ∃ r : alloc.vec.Vec I64, assign_bikes workers bikes = ok r) := by
    sorry

  /-- Define D(i,j) = |workers[i][0] - bikes[j][0]| + |workers[i][1] - bikes[j][1]|, and let i_0,...,i_{n-1} be the worker indices in the order selected by the greedy process of spec_1. Whenever assign_bikes(workers, bikes) returns a result r, for every worker i and every bike k such that r[t] = k for some t != i, if the pair (D(i,k), k) is lexicographically smaller than (D(i,r[i]), r[i]), then t occurs before i in the selection order.
    Preconditions: Let n = len(workers) and m = len(bikes). Assume 1 <= n <= m <= 1000; every workers[i] and bikes[j] is a vector of length 2; every coordinate is an integer with 0 <= coordinate <= 1000; worker positions are pairwise distinct and bike positions are pairwise distinct. -/
  theorem spec_11 (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
      (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r) :
      ∀ i k t : Nat, i < workers.val.length → k < bikes.val.length →
        t < workers.val.length → t ≠ i → ent r t = (k : ℤ) →
        keyLt2 (D workers bikes) (i, k) (i, entNat r i) →
        before (order workers bikes) t i := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (workers bikes : Slice (alloc.vec.Vec I64)) (hpre : Pre workers bikes)
        (r : alloc.vec.Vec I64) (hr : assign_bikes workers bikes = ok r), ∀ i k t : Nat, i < workers.val.length → k < bikes.val.length →
          t < workers.val.length → t ≠ i → ent r t = (k : ℤ) →
          keyLt2 (D workers bikes) (i, k) (i, entNat r i) →
          before (order workers bikes) t i) := by
    sorry

  end AegisSpec.AssignBikes
