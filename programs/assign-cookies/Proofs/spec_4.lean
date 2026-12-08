import Aegis.FindContentChildren.Code.Funs

/-
Proof of `spec_4` (assign-cookies).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.FindContentChildren.find_content_children`

LeetCode problem `assign-cookies`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

/-- The underlying list of `Vec.from l h` has length `l.length`. -/
theorem vec_from_val_length (l : List Std.I64) (h : l.length ≤ Usize.max) :
    ((alloc.vec.Vec.from l h).val).length = l.length := by
  show (Data.ListN.ListN.fromList l).toList.length = l.length
  exact Data.ListN.ListN_length (Data.ListN.ListN.fromList l)

/-- `Usize.numBits` is at least `16`. -/
theorem sixteen_le_usize_numBits : (16 : ℕ) ≤ Usize.numBits := by
  rw [Usize.numBits_eq]
  exact System.Platform.sixteen_le_numBits

/-- A natural number below `2 ^ Usize.numBits` is at most `Usize.max`. -/
theorem small_le_usize_max (n : ℕ) (hn : n < 2 ^ Usize.numBits) :
    n ≤ Usize.max := by
  rw [Usize.max_def]
  have h1 : (1 : ℕ) ≤ 2 ^ Usize.numBits := Nat.one_le_two_pow
  omega

/-- Any length bounded by `30000` is within `Usize.max`. -/
theorem len_le_usize_max (n : ℕ) (hn : n ≤ 30000) : n ≤ Usize.max := by
  apply small_le_usize_max
  have h16 : (16 : Nat) ≤ Usize.numBits := sixteen_le_usize_numBits
  calc n ≤ 30000 := hn
    _ < 2 ^ 16 := by norm_num
    _ ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16

/-- Pushing succeeds when the resulting length is within `Usize.max`. -/
theorem push_eq_ok (greeds : alloc.vec.Vec Std.I64) (x : Std.I64)
    (hlen : greeds.val.length + 1 ≤ Usize.max) :
    greeds.push x = ok (alloc.vec.Vec.from (greeds.val.concat x)
      (by rw [List.length_concat]; exact hlen)) := by
  unfold alloc.vec.Vec.push
  simp only
  have hcond : (decide ((greeds.val).length + 1 ≤ U32.max) ||
      decide ((greeds.val).length + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hlen
  rw [dif_pos hcond]



namespace AegisSpec.FindContentChildren

/-- For the custom Aeneas `Slice`, the in-bounds optional access returns the element. -/
theorem slice_getElem?_pos (a : Slice Std.I64) (j : Std.Usize)
    (hj : j < a.len) : a[j]? = some a[j] := by
  have hjl : (j : Nat) < a.val.length := hj
  show (a.val)[(j : Nat)]? = some a[j]
  rw [List.getElem?_eq_getElem hjl]
  rfl

open Aegis.FindContentChildren (find_content_children)

def EntriesInRange (l : List Std.I64) : Prop :=
  ∀ (i : Nat) (hi : i < l.length), 1 ≤ (l[i]).val ∧ (l[i]).val ≤ 2147483647

def Feasible (g s : Slice Std.I64) (C : Finset (Fin g.val.length)) : Prop :=
  ∃ f : {i : Fin g.val.length // i ∈ C} → Fin s.val.length,
    Function.Injective f ∧
      ∀ (i : {i : Fin g.val.length // i ∈ C}),
        (g.val[i.1.val]).val ≤ (s.val[(f i).val]).val

def IsMaxFeasibleCard (g s : Slice Std.I64) (r : Int) : Prop :=
  (∃ C : Finset (Fin g.val.length), Feasible g s C ∧ (C.card : Int) = r) ∧
    ∀ C : Finset (Fin g.val.length), Feasible g s C → (C.card : Int) ≤ r

/-- The function returns a result r, and r is the maximum cardinality of a set C subset of {0,...,len(g)-1} for which there exists an injective function f from C to {0,...,len(s)-1} satisfying s[f(i)] >= g[i] for every i in C. The set C may be empty; f assigns each chosen child a distinct cookie large enough for that child.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_1 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val) := by
  sorry

/-- The function returns a result r and 0 <= r <= min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_2 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- The function returns some result r; it does not fail for any g and s satisfying the preconditions.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_3 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r) := by
  sorry

theorem loop1_empty (s : Slice Std.I64) (hs_empty : s.val.length = 0) :
    Aegis.FindContentChildren.find_content_children_loop1 s
      (alloc.vec.Vec.new Std.I64) 0#usize
      = ok (alloc.vec.Vec.new Std.I64) := by
  have hlen : s.len = 0#usize := UScalar.val_eq_imp_iff.mpr hs_empty
  unfold Aegis.FindContentChildren.find_content_children_loop1
    Aegis.FindContentChildren.find_content_children_loop1.body loop
  rw [hlen]
  simp only [lt_irrefl, if_false, bind_ok]

theorem loop2_body_empty (greeds : alloc.vec.Vec Std.I64)
    (cookies : alloc.vec.Vec Std.I64) (child cookie : Std.Usize) (content : Std.I64)
    (hcookies : alloc.vec.Vec.len cookies = 0#usize) :
    Aegis.FindContentChildren.find_content_children_loop2.body greeds cookies
      child cookie content = ok (ControlFlow.done content) := by
  have hfalse : ¬ (cookie < alloc.vec.Vec.len cookies) := by
    rw [hcookies]; simp
  unfold Aegis.FindContentChildren.find_content_children_loop2.body
  simp only []
  split_ifs <;> rfl

theorem loop2_empty (greeds : alloc.vec.Vec Std.I64)
    (cookies : alloc.vec.Vec Std.I64) (child cookie : Std.Usize) (content : Std.I64)
    (hcookies : alloc.vec.Vec.len cookies = 0#usize) :
    Aegis.FindContentChildren.find_content_children_loop2 greeds cookies
      child cookie content = ok content := by
  unfold Aegis.FindContentChildren.find_content_children_loop2 loop
  have hb : Aegis.FindContentChildren.find_content_children_loop2.body
      greeds cookies child cookie content
      = ok (ControlFlow.done content) :=
    loop2_body_empty greeds cookies child cookie content hcookies
  dsimp only
  rw [hb, bind_ok]

theorem slice_new_empty : (alloc.vec.Vec.new Std.I64).slice.val = [] := by
  exact (List.nil_eq.mpr rfl).symm

theorem sort_val_empty (s : Slice Std.I64) (hs : s.val = []) :
    ∃ t : Slice Std.I64, alloc.slice.Slice.sort core.cmp.OrdI64 s = ok t ∧ t.val = [] := by
  unfold alloc.slice.Slice.sort
  rw [hs]
  have hlen : ([] : List Std.I64).length ≤ Usize.max := by simp
  refine ⟨Slice.from ([] : List Std.I64) hlen, ?_, rfl⟩
  show (do
      let l ← AegisShim.sortList core.cmp.OrdI64.cmp []
      if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail Error.panic)
      = ok (Slice.from ([] : List Std.I64) hlen)
  simp only [AegisShim.sortList, bind_ok]
  rw [dif_pos hlen]

/-- Adding one to a 32-bit `Usize` that is below the top value succeeds in the
clear. -/
theorem usize_add_one (i : Std.Usize) (hi : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, hi⟩ := by
  show UScalar.add i (Std.Usize.ofNat 1 (_)) = _
  show UScalar.tryMk UScalarTy.Usize (i.val + 1) = _
  unfold UScalar.tryMk
  rw [UScalar.tryMkOpt]
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    simp only [UScalar.check_bounds]
    rw [decide_eq_true_eq]
    exact hi
  rw [dif_pos hb]
  rfl

/-- `sortInsert` always succeeds and its result has length one more than the
input list, provided the comparator never fails. -/
theorem sortInsert_length_eq {α : Type u} (cmp : α → α → Result Ordering)
    (hcmp : ∀ a b, ∃ o, cmp a b = ok o) (x : α) (r : List α) :
    ∃ rr : List α, AegisShim.sortInsert cmp x r = ok rr ∧ rr.length = r.length + 1 := by
  cases r with
  | nil =>
    refine ⟨[x], ?_, by simp [AegisShim.sortInsert]⟩
    rfl
  | cons y ys =>
    -- `sortInsert cmp x (y :: ys)` unfolds to a do-block driven by `cmp x y`.
    have heq : AegisShim.sortInsert cmp x (y :: ys) =
        (do let c ← cmp x y
            if c == .gt then do
              let r ← AegisShim.sortInsert cmp x ys
              ok (y :: r)
            else ok (x :: y :: ys)) := rfl
    rw [heq]
    obtain ⟨c, hc⟩ := hcmp x y
    rw [hc, bind_ok]
    by_cases hgt' : (c == .gt) = true
    · rw [if_pos hgt']
      obtain ⟨rr, hrr, hr_len⟩ :=
        sortInsert_length_eq cmp hcmp x ys
      refine ⟨y :: rr, ?_, by simp [hr_len]⟩
      rw [hrr]; simp only [bind_ok]
    · rw [if_neg hgt']
      exact ⟨x :: y :: ys, rfl, by simp⟩

/-- `sortList` always succeeds and its result has the same length as the
input list, provided the comparator never fails. -/
theorem sortList_length_eq {α : Type u} (cmp : α → α → Result Ordering)
    (hcmp : ∀ a b, ∃ o, cmp a b = ok o) :
    ∀ (l : List α), ∃ r : List α, AegisShim.sortList cmp l = ok r ∧ r.length = l.length := by
  intro l
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨r, hr, hrlen⟩ := ih
    simp only [AegisShim.sortList, bind_ok, hr]
    obtain ⟨rr, hrr, hr_len⟩ := sortInsert_length_eq cmp hcmp x r
    exact ⟨rr, by rw [hrr], by simp [hr_len, hrlen]⟩

theorem ordI64_cmp_always_succeeds (a b : Std.I64) :
    ∃ o, core.cmp.OrdI64.cmp a b = ok o :=
  ⟨core.cmp.impls.OrdI64.cmp a b, rfl⟩

theorem sort_val_ok_of_length_le (s : Slice Std.I64) (h : s.val.length ≤ Usize.max) :
    ∃ t : Slice Std.I64, alloc.slice.Slice.sort core.cmp.OrdI64 s = ok t := by
  obtain ⟨r, hr, hrlen⟩ :=
    sortList_length_eq core.cmp.OrdI64.cmp (fun a b => ordI64_cmp_always_succeeds a b) s.val
  have hle : r.length ≤ Usize.max := by rw [hrlen]; exact h
  refine ⟨Slice.from r hle, ?_⟩
  unfold alloc.slice.Slice.sort
  show (do
      let l ← AegisShim.sortList core.cmp.OrdI64.cmp s.val
      if h' : l.length ≤ Usize.max then ok (Slice.from l h') else fail Error.panic)
      = ok (Slice.from r hle)
  rw [hr]
  simp only [bind_ok]
  rw [dif_pos hle]

/-- Arithmetic identity used in the `loop0` success invariant. -/
theorem loop0_len_arith (greeds_len g_len i : Nat) (hlt : i < g_len) :
    greeds_len + 1 + (g_len - (i + 1)) = greeds_len + (g_len - i) := by
  omega

theorem loop0_success (g : Slice Std.I64) (hg_len : g.val.length ≤ 30000)
    (greeds : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (hlen : greeds.val.length ≤ i.val) :
    ∃ v, Aegis.FindContentChildren.find_content_children_loop0 g greeds i = ok v ∧
      v.val.length = greeds.val.length + (g.val.length - i.val) := by
  -- Strong induction on the number of remaining iterations, with the index
  -- generalized so that the recursion hypothesis applies to `i + 1`.
  have main : ∀ (n : Nat) (greeds : alloc.vec.Vec Std.I64) (i : Std.Usize),
      g.val.length - i.val = n → greeds.val.length ≤ i.val →
      ∃ v, Aegis.FindContentChildren.find_content_children_loop0 g greeds i = ok v ∧
        v.val.length = greeds.val.length + (g.val.length - i.val) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro greeds i hn hlen
      unfold Aegis.FindContentChildren.find_content_children_loop0
        Aegis.FindContentChildren.find_content_children_loop0.body loop
      by_cases hlt : i < g.len
      · -- one more iteration, then recurse with i + 1
        simp only [hlt, ite_true]
        -- index_usize succeeds, returning some value `x`; the exact value is
        -- irrelevant: only the length bound for the push matters.
        obtain ⟨x, hx⟩ : ∃ x, Slice.index_usize g i = ok x := by
          refine ⟨(g[i]), ?_⟩
          unfold Slice.index_usize
          rw [slice_getElem?_pos g i hlt]
        rw [hx]
        simp only [bind_ok]
        -- `i.val < g.val.length ≤ 30000 < 2^16 ≤ 2^numBits`, so no overflow.
        have hvlt : i.val < g.val.length := hlt
        have hbnd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h16 : (16 : Nat) ≤ UScalarTy.Usize.numBits := by
            show (16 : Nat) ≤ System.Platform.numBits
            exact System.Platform.sixteen_le_numBits
          calc i.val + 1 ≤ 30000 := by omega
            _ < 2 ^ 16 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
        -- rewrite the `i + 1#usize` step as a successful `ok`, then recurse.
        rw [usize_add_one i hbnd]
        simp only [bind_ok]
        -- The push of `g[i]` succeeds since the length bound holds.
        have hclen : (greeds.val.concat x).length ≤ Usize.max := by
          rw [List.length_concat]
          apply len_le_usize_max
          have hstep : greeds.val.length + 1 ≤ i.val + 1 :=
            Nat.add_le_add_right hlen 1
          omega
        have hpush : greeds.push x = ok (alloc.vec.Vec.from (greeds.val.concat x)
            hclen) := by
          apply push_eq_ok
          apply small_le_usize_max
          have h16 : (16 : Nat) ≤ Usize.numBits := sixteen_le_usize_numBits
          have hb : greeds.val.length + 1 < 2 ^ Usize.numBits := by
            have hstep : greeds.val.length + 1 ≤ i.val + 1 :=
              Nat.add_le_add_right hlen 1
            have hi30000 : i.val + 1 ≤ 30000 := by omega
            calc greeds.val.length + 1 ≤ i.val + 1 := hstep
              _ ≤ 30000 := hi30000
              _ < 2 ^ 16 := by norm_num
              _ ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) h16
          exact hb
        rw [hpush]
        simp only [bind_ok]
        -- recurse: the new index is `i + 1`, new greeds is the pushed vector.
        obtain ⟨v, hv_eq, hv_len⟩ :=
          ih (g.val.length - (i.val + 1)) (by omega)
            (alloc.vec.Vec.from (greeds.val.concat x) hclen)
            ({ toFin := ⟨i.val + 1, hbnd⟩ }#uscalar) (by rfl)
            (by
              show (alloc.vec.Vec.from (greeds.val.concat x) hclen).val.length
                ≤ i.val + 1
              rw [vec_from_val_length]
              rw [List.length_concat]
              have hle : greeds.val.length + 1 ≤ i.val + 1 :=
                Nat.add_le_add_right hlen 1
              omega)
        refine ⟨v, hv_eq, ?_⟩
        -- the length equation for the pushed vector at index `i+1`
        show v.val.length = greeds.val.length + (g.val.length - i.val)
        have hival : ({ toFin := ⟨i.val + 1, hbnd⟩ }#uscalar).val = i.val + 1 := rfl
        rw [hv_len, vec_from_val_length, List.length_concat, hival]
        exact loop0_len_arith greeds.val.length g.val.length i.val hvlt
      · -- termination: done greeds
        simp only [hlt, ite_false, bind_ok]
        refine ⟨greeds, rfl, ?_⟩
        -- at termination `i.val ≥ g.val.length`, so the remaining count is 0.
        have hge : g.val.length ≤ i.val := by
          have : ¬ (i.val < g.val.length) := fun h => hlt h
          omega
        have h0 : g.val.length - i.val = 0 := by omega
        omega
  exact main _ greeds i rfl hlen

/-- If len(s) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_4 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  have hres : find_content_children g s = ok (⟨0⟩ : Std.I64) := by
    unfold find_content_children
    rw [loop1_empty s hs_empty]
    dsimp only [lift]
    simp only [bind_ok]
    -- loop0 succeeds, producing some greeds vector.
    obtain ⟨greeds1, hgreeds1_eq, hgreeds1_len⟩ :=
      loop0_success g hg_len (alloc.vec.Vec.new Std.I64) 0#usize
      (by show (alloc.vec.Vec.new Std.I64).val.length ≤ (0#usize).val; simp)
    rw [hgreeds1_eq]
    simp only [bind_ok]
    -- The first sort runs on the slice of `greeds1` (length = len g ≤ 30000).
    have hgreeds_slice : greeds1.val.length ≤ Usize.max := by
      have : greeds1.val.length = g.val.length := by
        rw [hgreeds1_len]; simp
      rw [this]; exact len_le_usize_max _ hg_len
    obtain ⟨t2, ht2⟩ := sort_val_ok_of_length_le greeds1.slice hgreeds_slice
    -- The second sort runs on the empty cookies slice.
    obtain ⟨t4, ht4, ht4val⟩ :=
      sort_val_empty ((alloc.vec.Vec.new Std.I64).slice) slice_new_empty
    -- The resulting cookie vector (built from the empty slice `t4`) is empty.
    have hclen : alloc.vec.Vec.len ((fun s => { slice := s }) t4) = 0#usize := by
      apply UScalar.val_eq_imp_iff.mpr
      show t4.val.length = 0
      rw [ht4val]; rfl
    simp only [alloc.vec.Vec.deref_mut]
    -- Collapse the two sorts and the associated binds.
    show (do
        let s2 ← alloc.slice.Slice.sort core.cmp.OrdI64 greeds1.slice
        let s4 ← alloc.slice.Slice.sort core.cmp.OrdI64
          (alloc.vec.Vec.new Std.I64).slice
        Aegis.FindContentChildren.find_content_children_loop2
          ((fun s => { slice := s }) s2) ((fun s => { slice := s }) s4)
          0#usize 0#usize 0#i64) = ok (0#iscalar)
    simp only [ht2, ht4, bind_ok]
    -- Now the cookies vector is empty, so `loop2` returns `0`.
    exact loop2_empty _ _ _ _ _ hclen
  exact ⟨⟨0⟩, hres, rfl⟩

theorem spec_4_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- If len(g) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_5 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- If for every i with 0 <= i < len(g) and every j with 0 <= j < len(s), s[j] < g[i], then the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(s) > 0, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_6 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns r = len(g).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(g) <= len(s), for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647 and g[i] <= s[i], and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_7 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val), ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int)) := by
  sorry

/-- If every child has greed factor 1, then the function returns r = min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, for every i with 0 <= i < len(g), g[i] = 1, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_8 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r = r'.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and there is a bijection pi from {0,...,len(g)-1} onto itself such that g'[i] = g[pi(i)] for every i with 0 <= i < len(g). -/
theorem spec_9 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r' := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r = r'.
  Preconditions: Both (g,s) and (g,s') satisfy: len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and there is a bijection pi from {0,...,len(s)-1} onto itself such that s'[j] = s[pi(j)] for every j with 0 <= j < len(s). -/
theorem spec_10 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r' := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r' <= r + 1.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(s') = len(s)+1 <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Moreover, s' is obtained by appending one value v to s: for 0 <= i < len(s), s'[i] = s[i], and s'[len(s)] = v with 1 <= v <= 2147483647. -/
theorem spec_11 (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r'.
  Preconditions: Both (g,s) and (g,s') satisfy len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and for every j with 0 <= j < len(s), s'[j] >= s[j]. -/
theorem spec_12 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r <= r' <= r + 1.
  Preconditions: Both (g,s) and (g',s) satisfy len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g)+1 and there is a value v with 1 <= v <= 2147483647 such that for 0 <= i < len(g), g'[i] = g[i], and g'[len(g)] = v. -/
theorem spec_13 (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r' <= r.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and for every i with 0 <= i < len(g), g'[i] >= g[i]. -/
theorem spec_14 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val) := by
  sorry

/-- The function returns r = 1 if there exists j with 0 <= j < len(s) and s[j] >= g[0], and returns r = 0 otherwise.
  Preconditions: len(g) = 1, len(s) <= 30000, 1 <= g[0] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_15 (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0) := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 1 if there exists i with 0 <= i < len(g) and g[i] <= s[0], and returns r = 0 otherwise.
  Preconditions: len(s) = 1, len(g) <= 30000, 1 <= s[0] <= 2147483647, and for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647. -/
theorem spec_16 (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 0 if and only if there is no pair (i,j) with 0 <= i < len(g), 0 <= j < len(s), and s[j] >= g[i].
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_17 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val) := by
  sorry

theorem spec_17_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val)) := by
  sorry

end AegisSpec.FindContentChildren
