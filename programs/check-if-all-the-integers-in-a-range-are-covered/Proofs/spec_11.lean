import Aegis.IsCovered.Code.Funs

/-
Proof of `spec_11` (check-if-all-the-integers-in-a-range-are-covered).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsCovered.Semantics

/-!
Semantics of `Aegis.IsCovered.is_covered`.
-/

open Aeneas Aeneas.Std Result
  Aegis.IsCovered

namespace Aegis.IsCovered

/-- One unfolding step of the inner loop via `loop.eq_def`. -/
theorem is_covered_loop0_loop0_step
    (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (covered : Bool) (i : Std.Usize) :
    is_covered_loop0_loop0 ranges x covered i =
      loop (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2) (covered, i) := by
  rfl

/-- In-bounds slice indexing succeeds. -/
theorem index_usize_eq_ok {α : Type} (s : Slice α) (i : Std.Usize) (a : α)
    (ha : s[i]? = some a) : Aeneas.Std.Slice.index_usize s i = ok a := by
  unfold Aeneas.Std.Slice.index_usize
  rw [ha]

-- reduce Vec.index to ok of the element, when in bounds
theorem vec_index_eq_ok (row : alloc.vec.Vec Std.I64) (k : Std.Usize)
    (h : (k : ℕ) < row.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) row k
      = ok (row.val[(k:ℕ)]'h) := by
  show (row.slice).index_usize k = ok (row.val[(k:ℕ)]'h)
  apply index_usize_eq_ok (row.slice) k (row.val[(k:ℕ)]'h)
  show row.slice[k]? = some (row.val[(k:ℕ)]'h)
  have h2 : row.slice[k]? = row.val[k]? := rfl
  rw [h2]
  exact List.getElem?_eq_getElem h

-- body reduction, in bounds case
theorem body_step_in (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (covered : Bool)
    (i : Std.Usize) (hi : (i:ℕ) < ranges.val.length)
    (h0 : (0:ℕ) < (ranges.val[(i:ℕ)]'hi).val.length)
    (h1 : (1:ℕ) < (ranges.val[(i:ℕ)]'hi).val.length) :
    is_covered_loop0_loop0.body ranges x covered i
      = ((if ((ranges.val[(i:ℕ)]'hi).val[0]'h0) ≤ x then
            (if x ≤ ((ranges.val[(i:ℕ)]'hi).val[1]'h1) then ok true else ok covered)
            else ok covered) >>= fun covered1 =>
              (i + 1#usize) >>= fun i4 => ok (ControlFlow.cont (covered1, i4)) :
            Result (ControlFlow (Bool × Std.Usize) Bool)) := by
  have hidx : ranges[i]? = some (ranges.val[(i:ℕ)]'hi) := by
    show ranges.val[(i:ℕ)]? = some (ranges.val[(i:ℕ)]'hi)
    exact List.getElem?_eq_getElem hi
  unfold is_covered_loop0_loop0.body
  rw [show (Aeneas.Std.Slice.index_usize ranges i) = ok (ranges.val[(i:ℕ)]'hi) from
    index_usize_eq_ok ranges i (ranges.val[(i:ℕ)]'hi) hidx]
  have hilt : i < ranges.len := by
    have hlen : (ranges.len : ℕ) = ranges.val.length := rfl
    have : (i : ℕ) < (ranges.len : ℕ) := by rw [hlen]; exact hi
    exact_mod_cast this
  rw [if_pos hilt]
  simp only [bind_ok]
  rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (ranges.val[(i:ℕ)]'hi) 0#usize) = ok ((ranges.val[(i:ℕ)]'hi).val[0]'h0) from
    vec_index_eq_ok (ranges.val[(i:ℕ)]'hi) 0#usize h0]
  simp only [bind_ok]
  rw [show (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
      (ranges.val[(i:ℕ)]'hi) 1#usize) = ok ((ranges.val[(i:ℕ)]'hi).val[1]'h1) from
    vec_index_eq_ok (ranges.val[(i:ℕ)]'hi) 1#usize h1]
  simp only [bind_ok]
  rfl

/-- Whether a row of length 2 covers point `x`. -/
def RowCovers (row : alloc.vec.Vec Std.I64) (x : Std.I64) (h : row.val.length = 2) : Prop :=
  row.val[0]'(by omega) ≤ x ∧ x ≤ row.val[1]'(by omega)

/-- Whether index `j` covers point `x` (false when out of bounds or wrong row length). -/
def CoversIdx (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (j : ℕ) : Prop :=
  match h : ranges.val[j]? with
  | some row => ∃ hlen : row.val.length = 2, RowCovers row x hlen
  | none => False

/-- Compute `i + 1` in the scalar monad when the value does not wrap. -/
theorem add_one_usize_eq_ok (i : Std.Usize)
    (h : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result (UScalar UScalarTy.Usize))
      = ok (⟨(i : ℕ) + 1, h⟩) := by
  show UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNatCore Aeneas.Std.UScalar.check_bounds
  rw [dif_pos (by simpa using h)]
  rfl



/-- Reduction of the scalar addition `x + 1` when the value does not overflow. -/
theorem add_one_i64_eq_ok (x : Std.I64)
    (hx1 : -(2 ^ 63) ≤ x.val) (hx2 : x.val < 2 ^ 63 - 1) :
    (x + 1#i64 : Result Std.I64)
      = ok (Aeneas.Std.IScalar.ofIntCore (x.val + 1)
          (by constructor <;> simp [IScalarTy.I64_numBits_eq] <;> omega)) := by
  show Aeneas.Std.IScalar.add x (1#i64) = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hcond : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (x.val : Int) + (1 : Int) ∧
      (x.val : Int) + (1 : Int) < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    rw [IScalarTy.I64_numBits_eq]; constructor <;> omega
  rw [dif_pos (by simpa using hcond)]
  rfl

/-- Reduction of the nested bind chain appearing in one in-bounds iteration. -/
theorem inner_bind_reduce (i : Std.Usize) (v : Std.Usize) (c1 : Bool)
    (hadd : (i + 1#usize : Result (UScalar UScalarTy.Usize)) = ok v) :
    (ok c1 >>=
      fun covered1 => ((i + 1#usize : Result (UScalar UScalarTy.Usize)) >>=
        fun i4 => ok (ControlFlow.cont (covered1, i4)))
      : Result (ControlFlow (Bool × Std.Usize) Bool))
      = ok (ControlFlow.cont (c1, v)) := by
  show Std.bind (ok c1) _ = _
  rw [bind_ok, hadd]
  show Std.bind (ok v) _ = _
  rw [bind_ok]

/-- If index `i` does not cover `x`, then "some index `≥ i` covers" is equivalent to
    "some index `≥ i+1` covers". -/
theorem covers_idx_succ_iff (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (i : ℕ) (hlen : ranges.val.length ≤ 2 ^ 32 - 1)
    (hnot : ¬ CoversIdx ranges x i) :
    (∃ j, i ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j) ↔
      (∃ j, i + 1 ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j) := by
  constructor
  · rintro ⟨j, hij, hjlen, hcov⟩
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact ⟨j, by omega, hjlen, hcov⟩
    · -- j = i but i does not cover, contradiction
      have : j = i := by omega
      exact absurd (this ▸ hcov) hnot
  · rintro ⟨j, hij, hjlen, hcov⟩
    exact ⟨j, by omega, hjlen, hcov⟩

open Classical in
/-- Characterization of the inner loop: it returns `covered` OR whether some index
    `j` with `i ≤ j < len` covers the point `x`. -/
theorem inner_char (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64) (covered : Bool)
    (i : Std.Usize) (hlen : ∀ j (hj : j < ranges.val.length),
      (ranges.val[j]'hj).val.length = 2)
    (hlen_le : ranges.val.length ≤ 2 ^ 32 - 1) :
    is_covered_loop0_loop0 ranges x covered i
      = ok (covered || decide (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧
          CoversIdx ranges x j)) := by
  -- strong induction on the number of remaining indices
  generalize hm : (ranges.val.length : ℕ) - (i : ℕ) = n
  induction n using Nat.strong_induction_on generalizing i covered with
  | _ n IH =>
    by_cases hib : (i : ℕ) < ranges.val.length
    · -- in bounds: one iteration of the inner loop
      have hstep := is_covered_loop0_loop0_step ranges x covered i
      have h0 : (0:ℕ) < (ranges.val[(i:ℕ)]'hib).val.length := by
        have := hlen i hib; omega
      have h1 : (1:ℕ) < (ranges.val[(i:ℕ)]'hib).val.length := by
        have := hlen i hib; omega
      rw [hstep, loop.eq_def]
      simp only [body_step_in ranges x covered i hib h0 h1]
      -- reduce the scalar addition
      have hlt : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hnb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        have h32 : 32 ≤ System.Platform.numBits := System.Platform.le_numBits
        have hpow : (2:ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
        have hi_lt : (i : ℕ) < ranges.val.length := hib
        rw [hnb]
        omega
      -- the add value as a Usize
      have hadd := add_one_usize_eq_ok i hlt
      -- reduce the inner bind: case split on the coverage conditions
      by_cases hc0 : (ranges.val[(i:ℕ)]'hib).val[0]'h0 ≤ x
      · by_cases hc1 : x ≤ (ranges.val[(i:ℕ)]'hib).val[1]'h1
        · -- row covers: covered1 = true, index i covers
          have hcover : CoversIdx ranges x (i:ℕ) := by
            have hidx : ranges.val[(i:ℕ)]? = some (ranges.val[(i:ℕ)]'hib) := by
              exact List.getElem?_eq_getElem hib
            unfold CoversIdx
            rw [hidx]
            refine ⟨hlen i hib, ?_, ?_⟩ <;> simp_all [RowCovers]
          -- reduce: IF gives ok true, then add bind
          rw [if_pos hc0, if_pos hc1, inner_bind_reduce i
            (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) true hadd]
          -- now goal: (do let r ← ok (cont (true, i+1)); match r ...) = ok (covered || decide ...)
          simp only [bind_ok]
          -- now goal: loop ... (true, i+1) = ok (covered || decide ...)
          have key := IH ((ranges.val.length : ℕ) - ((i:ℕ) + 1)) (by omega) true
            (⟨(i:ℕ) + 1, hlt⟩) rfl
          rw [show loop (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2)
            (true, ⟨(i:ℕ) + 1, hlt⟩) = is_covered_loop0_loop0 ranges x true
              (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) from rfl]
          rw [key]
          -- both sides reduce to `ok true`
          have hex_i : ∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j :=
            ⟨(i:ℕ), le_refl _, hib, hcover⟩
          have hrhs : decide (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j)
              = true := by simp [hex_i]
          rw [Bool.true_or, hrhs, Bool.or_true]
        · -- hc1 false: row does not cover, covered1 = covered
          have hnot_cover : ¬ CoversIdx ranges x (i:ℕ) := by
            have hidx : ranges.val[(i:ℕ)]? = some (ranges.val[(i:ℕ)]'hib) := by
              exact List.getElem?_eq_getElem hib
            intro hcov
            unfold CoversIdx at hcov
            rw [hidx] at hcov
            obtain ⟨hlen2, hcov0, hcov1⟩ := hcov
            exact absurd hcov1 (by simpa [RowCovers] using hc1)
          rw [if_pos hc0, if_neg hc1, inner_bind_reduce i
            (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) covered hadd]
          simp only [bind_ok]
          -- apply IH with same covered
          have key := IH ((ranges.val.length : ℕ) - ((i:ℕ) + 1)) (by omega) covered
            (⟨(i:ℕ) + 1, hlt⟩) rfl
          rw [show loop (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2)
            (covered, ⟨(i:ℕ) + 1, hlt⟩) = is_covered_loop0_loop0 ranges x covered
              (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) from rfl]
          rw [key]
          -- the two decides agree since i does not cover
          have hiff := covers_idx_succ_iff ranges x (i:ℕ) hlen_le hnot_cover
          have heq : decide (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j)
              = decide (∃ j, ((⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) : ℕ) ≤ j ∧
                  j < ranges.val.length ∧ CoversIdx ranges x j) := by
            simp only [show ((⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) : ℕ) = (i:ℕ) + 1 from rfl]
            by_cases h : ∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j
            · rw [decide_eq_true_iff.mpr h, decide_eq_true_iff.mpr (hiff.mp h)]
            · rw [decide_eq_false_iff_not.mpr h, decide_eq_false_iff_not.mpr (fun hc => h (hiff.mpr hc))]
          rw [heq]
      · -- hc0 false: row does not cover, covered1 = covered
        have hnot_cover : ¬ CoversIdx ranges x (i:ℕ) := by
          have hidx : ranges.val[(i:ℕ)]? = some (ranges.val[(i:ℕ)]'hib) := by
            exact List.getElem?_eq_getElem hib
          intro hcov
          unfold CoversIdx at hcov
          rw [hidx] at hcov
          obtain ⟨hlen2, hcov0, hcov1⟩ := hcov
          exact absurd hcov0 (by simpa [RowCovers] using hc0)
        rw [if_neg hc0, inner_bind_reduce i
          (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) covered hadd]
        simp only [bind_ok]
        have key := IH ((ranges.val.length : ℕ) - ((i:ℕ) + 1)) (by omega) covered
          (⟨(i:ℕ) + 1, hlt⟩) rfl
        rw [show loop (fun p => is_covered_loop0_loop0.body ranges x p.1 p.2)
          (covered, ⟨(i:ℕ) + 1, hlt⟩) = is_covered_loop0_loop0 ranges x covered
            (⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) from rfl]
        rw [key]
        have hiff := covers_idx_succ_iff ranges x (i:ℕ) hlen_le hnot_cover
        have heq : decide (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j)
            = decide (∃ j, ((⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) : ℕ) ≤ j ∧
                j < ranges.val.length ∧ CoversIdx ranges x j) := by
          simp only [show ((⟨(i:ℕ) + 1, hlt⟩ : Std.Usize) : ℕ) = (i:ℕ) + 1 from rfl]
          by_cases h : ∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j
          · rw [decide_eq_true_iff.mpr h, decide_eq_true_iff.mpr (hiff.mp h)]
          · rw [decide_eq_false_iff_not.mpr h, decide_eq_false_iff_not.mpr (fun hc => h (hiff.mpr hc))]
        rw [heq]
    · -- out of bounds: loop terminates immediately with `covered`
      have hstep := is_covered_loop0_loop0_step ranges x covered i
      have hbody : is_covered_loop0_loop0.body ranges x covered i
          = ok (ControlFlow.done covered) := by
        unfold is_covered_loop0_loop0.body
        have hilt : ¬ i < ranges.len := by
          have hlen : (ranges.len : ℕ) = ranges.val.length := rfl
          intro hc
          apply hib
          rw [← hlen]
          exact_mod_cast hc
        rw [if_neg hilt]
      rw [hstep, loop.eq_def]
      simp only [bind_ok]
      rw [show is_covered_loop0_loop0.body ranges x covered i
            = ok (ControlFlow.done covered) from hbody]
      simp only [bind_ok]
      -- the existential is false since i ≥ len
      have hfalse : ¬ (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j) := by
        rintro ⟨j, hij, hjlen, _⟩
        apply hib
        omega
      rw [show decide (∃ j, (i : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j) = false
            from by simp [hfalse]]
      simp

open Classical in
/-- Specialized inner characterization at `covered = false`, `i = 0`. -/
theorem inner_char_main (ranges : Slice (alloc.vec.Vec Std.I64)) (x : Std.I64)
    (hlen : ∀ j (hj : j < ranges.val.length),
      (ranges.val[j]'hj).val.length = 2)
    (hlen_le : ranges.val.length ≤ 2 ^ 32 - 1) :
    is_covered_loop0_loop0 ranges x false 0#usize
      = ok (decide (∃ j, (0 : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j)) := by
  have := inner_char ranges x false 0#usize hlen hlen_le
  simpa using this

/-- Predicate: every point in `[x, right]` is covered by some interval. -/
def AllCovered (ranges : Slice (alloc.vec.Vec Std.I64)) (x right : Std.I64) : Prop :=
  ∀ y : Std.I64, x.val ≤ y.val → y.val ≤ right.val →
    ∃ j, j < ranges.val.length ∧ CoversIdx ranges y j

open Classical in
/-- Characterization of the outer loop. -/
theorem outer_char (ranges : Slice (alloc.vec.Vec Std.I64)) (right x : Std.I64)
    (hlen : ∀ j (hj : j < ranges.val.length),
      (ranges.val[j]'hj).val.length = 2)
    (hlen_le : ranges.val.length ≤ 2 ^ 32 - 1)
    (hlb : -(2 ^ 63) ≤ x.val) (hub : x.val ≤ 50) (hright_ub : right.val ≤ 50) :
    is_covered_loop0 ranges right x = ok true ↔ AllCovered ranges x right := by
  -- strong induction on the number of remaining points
  generalize hm : (right.val - x.val).toNat = n
  revert hlb hub hright_ub
  induction n using Nat.strong_induction_on generalizing x with
  | _ n IH =>
    intro hlb hub hright_ub
    rw [show is_covered_loop0 ranges right x
          = loop (fun x1 => is_covered_loop0.body ranges right x1) x from rfl,
        loop.eq_def]
    unfold is_covered_loop0.body
    by_cases hx : x.val ≤ right.val
    · -- run inner loop
      have hxle : x ≤ right := hx
      rw [if_pos hxle]
      have hinner := inner_char_main ranges x hlen hlen_le
      rw [show is_covered_loop0_loop0 ranges x false 0#usize
            = ok (decide (∃ j, (0 : ℕ) ≤ j ∧ j < ranges.val.length ∧
                CoversIdx ranges x j)) from hinner]
      simp only [bind_ok, decide_eq_true_eq]
      by_cases hcov : (∃ j, (0 : ℕ) ≤ j ∧ j < ranges.val.length ∧ CoversIdx ranges x j)
      · -- x is covered; check whether x = right or continue
        rw [if_pos hcov]
        -- the covering witness, valid at any point equal to x
        obtain ⟨_, hj0len, hj0cov⟩ := hcov.choose_spec
        have hwit : ∀ z : Std.I64, z.val = x.val →
            ∃ j, j < ranges.val.length ∧ CoversIdx ranges z j := by
          intro z hz
          have hzx : z = x := by
            apply Aeneas.Std.IScalar.val_eq_imp
            exact hz
          subst hzx
          exact ⟨hcov.choose, hj0len, hj0cov⟩
        by_cases hxr : x.val = right.val
        · -- last point: returns true
          rw [if_pos (show x = right from
            Aeneas.Std.IScalar.val_eq_imp x right (by omega))]
          have hlast : AllCovered ranges x right := by
            intro y hy1 hy2
            exact hwit y (by omega)
          simp only [bind_ok]
          constructor
          · intro _; exact hlast
          · intro _; trivial
        · -- continue to x+1
          have hxlt : x.val < right.val := lt_of_le_of_ne hx hxr
          rw [if_neg (show ¬ (x = right) from
            fun he => hxr (congrArg (fun w : Std.I64 => w.val) he))]
          have hx1 : (x + 1#i64 : Result Std.I64)
              = ok (Aeneas.Std.IScalar.ofIntCore (x.val + 1)
                  (by constructor <;> simp [IScalarTy.I64_numBits_eq] <;> omega)) :=
            add_one_i64_eq_ok x hlb (by omega)
          rw [hx1]
          simp only [bind_ok]
          set v : Std.I64 := Aeneas.Std.IScalar.ofIntCore (x.val + 1)
            (by constructor <;> simp [IScalarTy.I64_numBits_eq] <;> omega) with hv
          have hvval : v.val = x.val + 1 := Aeneas.Std.IScalar.ofInt_val_eq _
          have hlt : (right.val - v.val).toNat < n := by
            rw [hvval]; omega
          have hiff := IH ((right.val - v.val).toNat) hlt v rfl
          have hlbv : -(2 ^ 63) ≤ v.val := by rw [hvval]; omega
          have hubv : v.val ≤ 50 := by rw [hvval]; omega
          show (is_covered_loop0 ranges right v = ok true) ↔ AllCovered ranges x right
          rw [hiff hlbv hubv hright_ub]
          constructor
          · intro hcont
            intro y hy1 hy2
            rcases lt_or_ge y.val v.val with hlt_y | hge_y
            · exact hwit y (by omega)
            · exact hcont y (by omega) hy2
          · intro hacc
            intro y hy1 hy2
            rcases lt_or_ge y.val v.val with hlt_y | hge_y
            · exact hwit y (by omega)
            · exact hacc y (by omega) hy2
      · -- x not covered: returns false, and AllCovered is false
        rw [if_neg hcov]
        simp only [bind_ok]
        constructor
        · intro hcontra
          exact absurd hcontra (by simp)
        · intro hacc
          obtain ⟨j, hjlen, hcovj⟩ := hacc x le_rfl hx
          exact (hcov ⟨j, Nat.zero_le _, hjlen, hcovj⟩).elim
    · -- x > right: loop returns true, and AllCovered is vacuously true
      have hxnr : ¬ (x ≤ right) := fun h => hx (by exact h)
      rw [if_neg hxnr]
      have hvac : AllCovered ranges x right := by
        intro y hy1 hy2
        omega
      simp only [bind_ok]
      constructor
      · intro _; exact hvac
      · intro _; trivial

end Aegis.IsCovered

end -- Aegis.IsCovered.Semantics

/-!
# Specifications of `Aegis.IsCovered.is_covered`

LeetCode problem `check-if-all-the-integers-in-a-range-are-covered`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.IsCovered

  namespace AegisSpec.IsCovered

  def rowInts (row : alloc.vec.Vec Std.I64) : List Int := row.val.map (fun v => v.val)

  def IsIntervalAt (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (s e : Int) : Prop :=
    ∃ row : alloc.vec.Vec Std.I64, ranges.val[i]? = some row ∧ rowInts row = [s, e]

  def RowsWellFormed (ranges : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    1 ≤ ranges.val.length ∧ ranges.val.length ≤ 50 ∧
      ∀ i, i < ranges.val.length → ∃ s e : Int, IsIntervalAt ranges i s e ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50

  def BoundsWellFormed (left right : Std.I64) : Prop :=
    1 ≤ left.val ∧ left.val ≤ right.val ∧ right.val ≤ 50

  def CoversPoint (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (x : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ x ∧ x ≤ e

  def CoversInterval (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (l r : Int) : Prop :=
    ∃ s e : Int, IsIntervalAt ranges i s e ∧ s ≤ l ∧ r ≤ e

  def Covered (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64) : Prop :=
    ∀ x : Int, left.val ≤ x → x ≤ right.val →
      ∃ i, i < ranges.val.length ∧ CoversPoint ranges i x

  /-- The function returns a result r, and r is true if and only if for every integer x with left <= x <= right, there exists an index i with 0 <= i < len(ranges) such that start_i <= x <= end_i. Here start_i and end_i are the two entries of ranges[i], and intervals are inclusive.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_1 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r ∧ (r = true ↔ Covered ranges left right)) := by
    sorry

  /-- The function returns a result r and does not fail: it does not return an error, panic, or out-of-bounds/overflow failure for any input satisfying the preconditions.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_2 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right) :
      ∃ r : Bool, is_covered ranges left right = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right), ∃ r : Bool, is_covered ranges left right = ok r) := by
    sorry

  /-- Whenever the function returns false, there exists an integer x with left <= x <= right such that for every index i with 0 <= i < len(ranges), either x < start_i or x > end_i. In other words, a false answer always has a witness x in [left, right] that is not covered by any interval.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_3 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok false) :
      ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
        ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok false), ∃ x : Int, left.val ≤ x ∧ x ≤ right.val ∧
          ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e → (x < s ∨ e < x)) := by
    sorry

  /-- If there exists an index i with 0 <= i < len(ranges) such that start_i <= left and right <= end_i, then the function returns true.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_4 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val) :
      is_covered ranges left right = ok true := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∃ i, i < ranges.val.length ∧ CoversInterval ranges i left.val right.val), is_covered ranges left right = ok true) := by
    sorry

  /-- If for every index i with 0 <= i < len(ranges), either end_i < left or start_i > right, then the function returns false.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_5 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
        (e < left.val ∨ s > right.val)) :
      is_covered ranges left right = ok false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : ∀ i, i < ranges.val.length → ∀ s e : Int, IsIntervalAt ranges i s e →
          (e < left.val ∨ s > right.val)), is_covered ranges left right = ok false) := by
    sorry

  /-- For any array ranges' that is a permutation of ranges and satisfies the same interval constraints, if the function returns Boolean r on ranges with parameters left, right and returns Boolean r' on ranges' with the same left, right, then r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_6 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hR' : RowsWellFormed ranges')
      (hperm : ranges.val.Perm ranges'.val)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges' left right = ok r') :
      r = r' := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hR' : RowsWellFormed ranges')
        (hperm : ranges.val.Perm ranges'.val)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges' left right = ok r'), r = r') := by
    sorry

  /-- For any index i with 0 <= i < len(ranges) such that end_i < left or start_i > right, if ranges_without_i is obtained by deleting entry i from ranges and still satisfies 1 <= len(ranges_without_i) <= 50 and all interval constraints, then whenever the function returns Boolean r on ranges and Boolean r' on ranges_without_i with the same left, right, we have r = r'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_7 (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
      (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (i : Nat) (hi : i < ranges.val.length)
      (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
      (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
      (hRw : RowsWellFormed ranges_without_i)
      (r r' : Bool) (h : is_covered ranges left right = ok r)
      (h' : is_covered ranges_without_i left right = ok r') :
      r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (ranges ranges_without_i : Slice (alloc.vec.Vec Std.I64))
        (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (i : Nat) (hi : i < ranges.val.length)
        (hdisj : ∀ s e : Int, IsIntervalAt ranges i s e → (e < left.val ∨ s > right.val))
        (hdel : ranges_without_i.val = ranges.val.eraseIdx i)
        (hRw : RowsWellFormed ranges_without_i)
        (r r' : Bool) (h : is_covered ranges left right = ok r)
        (h' : is_covered ranges_without_i left right = ok r'), r = r') := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for any array ranges' obtained by appending one or more intervals [s, e] with 1 <= s <= e <= 50 and with len(ranges') <= 50, the function returns true on ranges' with the same left, right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_8 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
        extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
          ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
      (hlen : ranges'.val.length ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (happend : ∃ extra : List (alloc.vec.Vec Std.I64),
          extra ≠ [] ∧ ranges'.val = ranges.val ++ extra ∧
            ∀ row ∈ extra, ∃ s e : Int, rowInts row = [s, e] ∧ 1 ≤ s ∧ s ≤ e ∧ e ≤ 50)
        (hlen : ranges'.val.length ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every right' with left <= right' <= right, the function returns true on ranges with parameters left, right'.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_9 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val) :
      is_covered ranges left right' = ok true := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (right' : Std.I64) (h1 : left.val ≤ right'.val) (h2 : right'.val ≤ right.val), is_covered ranges left right' = ok true) := by
    sorry

  /-- If the function returns true on ranges with parameters left, right, then for every left' with left <= left' <= right, the function returns true on ranges with parameters left', right.
    Preconditions: Write len(ranges) for the number of intervals and, for each index i with 0 <= i < len(ranges), write ranges[i] = [start_i, end_i]. Preconditions: 1 <= len(ranges) <= 50; for every i with 0 <= i < len(ranges), ranges[i] has length exactly 2 and 1 <= start_i <= end_i <= 50; and 1 <= left <= right <= 50. -/
  theorem spec_10 (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (h : is_covered ranges left right = ok true)
      (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val) :
      is_covered ranges left' right = ok true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (ranges : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (h : is_covered ranges left right = ok true)
        (left' : Std.I64) (h1 : left.val ≤ left'.val) (h2 : left'.val ≤ right.val), is_covered ranges left' right = ok true) := by
    sorry

  /-- An interval row has length exactly two. -/
  theorem row_length_two (ranges : Slice (alloc.vec.Vec Std.I64)) (i : Nat) (s e : Int)
      (hi : IsIntervalAt ranges i s e) :
      ∃ row : alloc.vec.Vec Std.I64, ranges.val[i]? = some row ∧ row.val.length = 2 := by
    obtain ⟨row, hidx, hrow⟩ := hi
    refine ⟨row, hidx, ?_⟩
    -- rowInts row = row.val.map (·.val) = [s,e]
    have hmap : row.val.map (fun v => v.val) = [s, e] := hrow
    have hlen : (row.val.map (fun v => v.val)).length = ([s, e] : List Int).length := by
      rw [hmap]
    simpa using hlen

  /-- Under the length-two hypothesis, `CoversIdx` at index `j` is equivalent to
      `CoversPoint` (existence of an interval at `j` covering the point). -/
  theorem coversIdx_iff (ranges : Slice (alloc.vec.Vec Std.I64)) (y : Std.I64) (j : ℕ)
      (hj : j < ranges.val.length)
      (hlen2 : (ranges.val[j]'hj).val.length = 2) :
      CoversIdx ranges y j ↔
        ∃ s e : Int, IsIntervalAt ranges j s e ∧ s ≤ y.val ∧ y.val ≤ e := by
    set row := ranges.val[j]'hj with hrowdef
    have hib : j < ranges.val.length := hj
    have hidx : ranges.val[j]? = some row := List.getElem?_eq_getElem hib
    -- reduce CoversIdx to a statement about `row`
    have key : CoversIdx ranges y j ↔
        ∃ hlen : row.val.length = 2, RowCovers row y hlen := by
      show (match h : ranges.val[j]? with
        | some row => ∃ hlen : row.val.length = 2, RowCovers row y hlen
        | none => False) ↔ _
      rw [hidx]
    constructor
    · intro hcov
      rw [key] at hcov
      obtain ⟨hl, hc0, hc1⟩ := hcov
      -- hc0 : row[0] ≤ y, hc1 : y ≤ row[1]
      -- the row has length two, so equals [row0, row1]
      set a := row.val[0]'(by omega) with ha
      set b := row.val[1]'(by omega) with hb
      have hroweq : row.val = [a, b] :=
        List.eq_getElem_of_length_eq_two row.val hl
      -- rowInts row = [a.val, b.val]
      have hmap : rowInts row = [a.val, b.val] := by
        show row.val.map (fun v => v.val) = _
        rw [hroweq]
        rfl
      refine ⟨a.val, b.val, ?_, ?_, ?_⟩
      · exact ⟨row, hidx, hmap⟩
      · exact (IScalar.le_equiv _ _).mp hc0
      · exact (IScalar.le_equiv _ _).mp hc1
    · rintro ⟨s, e, hie, hs, he⟩
      have hlen : (ranges.val[j]'hj).val.length = 2 := by
        obtain ⟨r, hr, hr_len⟩ := row_length_two ranges j s e hie
        have hrr : ranges.val[j]'hj = r := by
          have h1 : ranges.val[j]? = some (ranges.val[j]'hj) :=
            List.getElem?_eq_getElem hj
          have h2 : ranges.val[j]? = some r := hr
          rw [h1] at h2
          exact (Option.some.injEq _ _ ▸ h2)
        rw [hrr]; exact hr_len
      obtain ⟨row2, hidx2, hrow2⟩ := hie
      -- row2 and row are the same row (both at index j)
      have hsame : row2 = row := by
        have h1 : ranges.val[j]? = some row2 := hidx2
        have h2 : ranges.val[j]? = some row := hidx
        rw [h1] at h2
        exact (Option.some.injEq _ _ ▸ h2)
      subst hsame
      rw [key]
      have hroweq : row.val = [row.val[0]'(by omega),
          row.val[1]'(by omega)] :=
        List.eq_getElem_of_length_eq_two row.val hlen
      have hm : [(row.val[0]'(by omega)).val, (row.val[1]'(by omega)).val] = [s, e] := by
        have h2 : row.val.map (fun v => v.val) = [s, e] := hrow2
        rw [hroweq] at h2
        simpa using h2
      have hm2 : (row.val[0]'(by omega)).val = s ∧ (row.val[1]'(by omega)).val = e := by
        simpa using hm
      refine ⟨hlen, ?_, ?_⟩
      · exact (IScalar.le_equiv _ _).mpr (by rw [hm2.1]; exact hs)
      · exact (IScalar.le_equiv _ _).mpr (by rw [hm2.2]; exact he)

  theorem spec_11 (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
      (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
      (hlen : ranges'.val.length = ranges.val.length)
      (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
        IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
          1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
      (h : is_covered ranges left right = ok true) :
      is_covered ranges' left right = ok true := by
    obtain ⟨hlen1, hlen50, hrowr⟩ := hR
    obtain ⟨hl1, hlR, hr50⟩ := hB
    -- length-2 hypothesis for ranges
    have hlen_r : ∀ j (hj : j < ranges.val.length),
        (ranges.val[j]).val.length = 2 := by
      intro j hj
      obtain ⟨s, e, hie, _, _, _⟩ := hrowr j hj
      obtain ⟨r, hr, hr_len⟩ := row_length_two ranges j s e hie
      have hjeq : ranges.val[j]? = some (ranges.val[j]'hj) :=
        List.getElem?_eq_getElem hj
      have hrr : ranges.val[j]'hj = r := by
        rw [hjeq] at hr
        exact (Option.some.injEq _ _ ▸ hr)
      rw [hrr]; exact hr_len
    have hlen_le : ranges.val.length ≤ 2 ^ 32 - 1 := by omega
    have hlb : -(2 ^ 63) ≤ left.val := by omega
    have hub : left.val ≤ 50 := by omega
    have hright_ub : right.val ≤ 50 := by omega
    -- Step 1: AllCovered ranges left right
    have hAllR : Aegis.IsCovered.AllCovered ranges left right := by
      have hiff := Aegis.IsCovered.outer_char ranges right left hlen_r hlen_le hlb hub hright_ub
      have hh : Aegis.IsCovered.is_covered_loop0 ranges right left = ok true := h
      exact (hiff.mp hh)
    -- Step 2: Covered ranges left right
    have hCoveredR : Covered ranges left right := by
      intro x hx1 hx2
      have hxlb : -(2 ^ 63) ≤ x := by omega
      have hxub : x ≤ 2 ^ 63 - 1 := by omega
      set xi : Std.I64 := Aeneas.Std.IScalar.ofIntCore x
        (by constructor <;> simp [IScalarTy.I64_numBits_eq] <;> omega) with hxi
      have hxival : xi.val = x := Aeneas.Std.IScalar.ofInt_val_eq _
      have := hAllR xi (by simp [hxival]; omega) (by simp [hxival]; omega)
      obtain ⟨j, hjlen, hcovj⟩ := this
      have hlen2 := hlen_r j hjlen
      have := (coversIdx_iff ranges xi j hjlen hlen2).mp hcovj
      obtain ⟨s, e, hie, hs, he⟩ := this
      rw [hxival] at hs he
      exact ⟨j, hjlen, ⟨s, e, hie, hs, he⟩⟩
    -- Step 3: Covered ranges' left right
    have hCoveredR' : Covered ranges' left right := by
      intro x hx1 hx2
      obtain ⟨i, hilen, s, e, hie, hs, he⟩ := hCoveredR x hx1 hx2
      obtain ⟨sr, er, s', e', hir, hir', hss, hse, hee, he50⟩ := hwide i hilen
      -- the interval at index i is unique, so [s,e] = [sr,er]
      have hseq : s = sr ∧ e = er := by
        obtain ⟨rowA, hidxA, hrowA⟩ := hie
        obtain ⟨rowB, hidxB, hrowB⟩ := hir
        have hsame : rowA = rowB := by
          have h1 : ranges.val[i]? = some rowA := hidxA
          have h2 : ranges.val[i]? = some rowB := hidxB
          rw [h1] at h2
          exact (Option.some.injEq _ _ ▸ h2)
        rw [hsame] at hrowA
        have heq : ([s, e] : List Int) = [sr, er] := by rw [← hrowA, hrowB]
        have hs' : s = sr := by simpa using congrArg List.head? heq
        have he' : e = er := by
          have := congrArg List.tail heq
          simpa using this
        exact ⟨hs', he'⟩
      refine ⟨i, ?_, s', e', hir', ?_, ?_⟩
      · rw [hlen]; exact hilen
      · omega
      · omega
    -- Step 4: AllCovered ranges' left right
    have hlen_r' : ∀ j (hj : j < ranges'.val.length),
        (ranges'.val[j]).val.length = 2 := by
      intro j hj
      have hjr : j < ranges.val.length := by rw [← hlen]; exact hj
      obtain ⟨s, e, s', e', hir, hir', _, _, _, _⟩ := hwide j hjr
      obtain ⟨r, hr, hr_len⟩ := row_length_two ranges' j s' e' hir'
      have hjeq : ranges'.val[j]? = some (ranges'.val[j]'hj) :=
        List.getElem?_eq_getElem hj
      have hrr : ranges'.val[j]'hj = r := by
        rw [hjeq] at hr
        exact (Option.some.injEq _ _ ▸ hr)
      rw [hrr]; exact hr_len
    have hlen_le' : ranges'.val.length ≤ 2 ^ 32 - 1 := by rw [hlen]; omega
    have hAllR' : Aegis.IsCovered.AllCovered ranges' left right := by
      intro y hy1 hy2
      have hcv := hCoveredR' y.val (by exact hy1) (by exact hy2)
      obtain ⟨i, hilen, s', e', hie, hs, he⟩ := hcv
      have hlen2 := hlen_r' i hilen
      exact ⟨i, hilen,
        (coversIdx_iff ranges' y i hilen hlen2).mpr ⟨s', e', hie, hs, he⟩⟩
    -- Step 5: conclude
    have hiff := Aegis.IsCovered.outer_char ranges' right left hlen_r' hlen_le' hlb hub hright_ub
    exact (hiff.mpr hAllR')

  theorem spec_11_neg :
      ¬ (∀ (ranges ranges' : Slice (alloc.vec.Vec Std.I64)) (left right : Std.I64)
        (hR : RowsWellFormed ranges) (hB : BoundsWellFormed left right)
        (hlen : ranges'.val.length = ranges.val.length)
        (hwide : ∀ i, i < ranges.val.length → ∃ s e s' e' : Int,
          IsIntervalAt ranges i s e ∧ IsIntervalAt ranges' i s' e' ∧
            1 ≤ s' ∧ s' ≤ s ∧ e ≤ e' ∧ e' ≤ 50)
        (h : is_covered ranges left right = ok true), is_covered ranges' left right = ok true) := by
    sorry

  end AegisSpec.IsCovered
