import Aegis.IsDecomposable.Code.Funs
import Aeneas

/-
Proof of `spec_1` (check-if-string-is-decomposable-into-value-equal-substrings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsDecomposable.Defs

/-!
Shared definitions used by the `Aegis.IsDecomposable` specification and its
characterization development.
-/

open Aeneas Aeneas.Std

namespace AegisSpec.IsDecomposable

/-- Pure run-length scan (mirrors the definition in `Specs.lean`). -/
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

/-- Run lengths of a list. -/
def RunLens (l : List Std.U8) : List ℕ := runScan none [] l

end AegisSpec.IsDecomposable

end -- Aegis.IsDecomposable.Defs

section -- inlined from Aegis.Decomposable

/-!
Characterization development for `Aegis.IsDecomposable.is_decomposable`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Aegis.IsDecomposable Result

namespace AegisSpec.IsDecomposable.Characterization

/-- Value of a `Usize` subtraction in the Result monad. -/
theorem usub_value (a b : Usize) (h : ¬ ((a:ℕ) < (b:ℕ))) :
    ∃ c : Usize, (a - b : Result Usize) = ok c ∧ (c:ℕ) = (a:ℕ) - (b:ℕ) := by
  refine ⟨⟨BitVec.ofNat UScalarTy.Usize.numBits ((a:ℕ)-(b:ℕ))⟩, ?_, ?_⟩
  · show UScalar.sub a b = _
    unfold UScalar.sub
    rw [if_neg h]
  · show (BitVec.ofNat UScalarTy.Usize.numBits ((a:ℕ)-(b:ℕ))).toNat = (a:ℕ)-(b:ℕ)
    rw [BitVec.toNat_ofNat]
    have h1 := UScalar.hmax a
    have hlt : (a:ℕ) - (b:ℕ) < 2 ^ UScalarTy.Usize.numBits := by
      have h2 : (a:ℕ) - (b:ℕ) ≤ (a:ℕ) := by omega
      omega
    exact Nat.mod_eq_of_lt hlt

/-- Value of a `Usize` modulo in the Result monad, with the divisor given
    explicitly as a `Usize`. -/
theorem umod_value (x d : Usize) (hd : (d:ℕ) ≠ 0) :
    ∃ c : Usize, (x % d : Result Usize) = ok c ∧ (c:ℕ) = (x:ℕ) % (d:ℕ) := by
  refine ⟨⟨BitVec.ofNat UScalarTy.Usize.numBits ((x:ℕ) % (d:ℕ))⟩, ?_, ?_⟩
  · show UScalar.rem x d = _
    unfold UScalar.rem
    have hcond : ((d:ℕ) != 0) = true := by simp [hd]
    rw [if_pos hcond, ok.injEq]
    congr 1
    rw [show (x.bv.umod d.bv) = (x.bv % d.bv) from BitVec.umod_eq _ _, BitVec.umod_def]
    congr 1
  · show (BitVec.ofNat UScalarTy.Usize.numBits ((x:ℕ) % (d:ℕ))).toNat = (x:ℕ) % (d:ℕ)
    rw [BitVec.toNat_ofNat]
    have hlt : (x:ℕ) % (d:ℕ) < 2 ^ UScalarTy.Usize.numBits := by
      have h1 := UScalar.hmax x
      have h2 : (x:ℕ) % (d:ℕ) < (d:ℕ) := Nat.mod_lt _ (by omega)
      have h3 := UScalar.hmax d
      omega
    exact Nat.mod_eq_of_lt hlt

/-- Running `runScan` with an accumulator just appends the result. -/
theorem runScan_general (cur : Option (Std.U8 × ℕ)) (acc : List ℕ) (l : List Std.U8) :
    runScan cur acc l = acc ++ runScan cur [] l := by
  induction l generalizing acc cur with
  | nil =>
      rcases cur with _ | ⟨c, k⟩
      · simp only [runScan, List.nil_append, List.append_nil]
      · simp only [runScan, List.nil_append, List.append_nil]
  | cons b rest ih =>
      rcases cur with _ | ⟨c, k⟩
      · -- cur = none
          have h1 := ih (some (b, 1)) acc
          simp only [runScan]
          rw [h1]
      · -- cur = some (c, k)
          by_cases hbc : b = c
          · have h1 := ih (some (c, k + 1)) acc
            simp only [runScan, hbc]
            rw [h1]
            simp
          · have h1 := ih (some (b, 1)) (acc ++ [k])
            have h2 := ih (some (b, 1)) ([] ++ [k])
            simp only [runScan, if_neg hbc]
            rw [h1, h2]
            simp

/-- When the head of `rest` differs from `c`, scanning an empty-prefixed
    state over `replicate 0 c ++ rest = rest` is a no-op, and scanning
    `replicate 1 c ++ rest` with an active run emits nothing extra. -/
theorem runScan_replicate_boundary (m : ℕ) (c : Std.U8) (rest : List Std.U8)
    (hrest : match rest with | [] => True | d :: _ => d ≠ c) :
    ∀ k : ℕ, runScan (some (c, k)) [] (List.replicate m c ++ rest) = (k + m) :: runScan none [] rest := by
  induction m with
  | zero =>
      intro k
      -- replicate 0 c ++ rest = rest, and the run must terminate immediately
      -- because the head of rest differs from c (or rest is empty)
      rcases rest with _ | ⟨d, rest'⟩
      · simp [runScan]
      · -- head d ≠ c, so scan terminates emitting k
        have hd : d ≠ c := hrest
        simp only [List.replicate_zero, List.nil_append, runScan, if_neg hd]
        rw [runScan_general (some (d, 1)) [k] rest']
        simp
  | succ p ih =>
      intro k
      have hhead : List.replicate (p + 1) c ++ rest = c :: (List.replicate p c ++ rest) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hhead]
      have hstep : runScan (some (c, k)) [] (c :: (List.replicate p c ++ rest)) =
          runScan (some (c, k + 1)) [] (List.replicate p c ++ rest) := by
        simp only [runScan, if_true]
      rw [hstep, ih (k + 1)]
      congr 1
      omega

/-- `runScan none []` on a block of `m` copies of `c` followed by `rest`
    (whose head differs from `c`) emits `m` as the first run length. -/
theorem runScan_replicate_append (m : ℕ) (c : Std.U8) (rest : List Std.U8)
    (hrest : match rest with | [] => True | d :: _ => d ≠ c) :
    runScan none [] (List.replicate (m + 1) c ++ rest) = (m + 1) :: runScan none [] rest := by
  have hhead : List.replicate (m + 1) c ++ rest = c :: (List.replicate m c ++ rest) := by
    rw [List.replicate_succ, List.cons_append]
  rw [hhead]
  show runScan (some (c, 1)) [] (List.replicate m c ++ rest) = _
  rw [runScan_replicate_boundary m c rest hrest 1]
  congr 1
  omega

/-- Drop decomposition: a maximal run of a single character splits the list.
    Kept here since the `Dev` directory is not a Lake library root. -/
theorem drop_run_decomp (l : List Std.U8) (i e : ℕ) (c : Std.U8)
    (hi : i ≤ l.length) (he : e ≤ l.length) (hie : i ≤ e)
    (hrun : ∀ k, i ≤ k → k < e → l[k]? = some c)
    (hbound : e = l.length ∨ l[e]? ≠ some c) :
    l.drop i = List.replicate (e - i) c ++ l.drop e := by
  have hsplit : l.drop i = (l.drop i).take (e - i) ++ (l.drop i).drop (e - i) := by
    rw [List.take_append_drop]
  have hdrop2 : (l.drop i).drop (e - i) = l.drop e := by
    rw [List.drop_drop]
    congr 1
    omega
  have htake : (l.drop i).take (e - i) = List.replicate (e - i) c := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_replicate]
      omega
    · intro j h1 h2
      simp only [List.length_take, List.length_drop, List.length_replicate] at h1
      have htakeb : j < ((l.drop i).take (e - i)).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hjlt : j < e - i := by omega
      have hlt : i + j < e := by omega
      have hjdrop : j < (l.drop i).length := by
        simp only [List.length_drop]; omega
      have hh := hrun (i + j) (by omega) hlt
      have hijlt : i + j < l.length := by omega
      rw [getElem?_pos l (i + j) hijlt] at hh
      have e1 : ((l.drop i).take (e - i))[j] = (l.drop i)[j] :=
        List.getElem_take (h := htakeb)
      have e2 := List.getElem_drop' (xs := l) (i := i) (j := j) hijlt
      have e3 : (List.replicate (e - i) c)[j] = c :=
        List.getElem_replicate (h := by simpa using h2)
      rw [e1, ← e2, e3]
      exact Option.some.inj hh
  rw [hsplit, hdrop2, htake]

/-- Bridge lemma: scanning from the start of a maximal run of length `e - i`
    (with `i ≤ e`, `e ≤ l.length`, all indices `[i,e)` equal to `c`, and `c`
    differing from the character at `e` or `e` being the end) emits `e - i`
    as the first run length. -/
theorem runRun_decomp (l : List Std.U8) (i e : ℕ) (c : Std.U8)
    (hi : i ≤ l.length) (he : e ≤ l.length) (hie : i < e)
    (hrun : ∀ k, i ≤ k → k < e → l[k]? = some c)
    (hbound : e = l.length ∨ l[e]? ≠ some c) :
    runScan none [] (l.drop i) = (e - i) :: runScan none [] (l.drop e) := by
  have hdecomp : l.drop i = List.replicate (e - i) c ++ l.drop e :=
    drop_run_decomp l i e c hi he (by omega) hrun hbound
  -- the head of `l.drop e` differs from `c` (or it is empty)
  have hrest : match l.drop e with | [] => True | d :: _ => d ≠ c := by
    rcases Nat.eq_or_lt_of_le he with hEnd | hlt
    · -- l.drop e is empty
      have hnil : l.drop e = [] := by rw [List.drop_eq_nil_iff]; omega
      rw [hnil]; trivial
    · -- l.drop e nonempty; head is at index e and differs from c
      rcases hdl : l.drop e with _ | ⟨d, drest⟩
      · exact trivial
      · -- head d is the element at index e
        show d ≠ c
        have hlen : e + 0 < l.length := by omega
        have hdrop_len : (l.drop e).length = l.length - e := by simp [List.length_drop]
        have hget : l[e + 0] = (l.drop e)[0]'(by omega) :=
          List.getElem_drop' (xs := l) (i := e) (j := 0) hlen
        have hhead : (l.drop e)[0]'(by omega) = d := by
          simp only [hdl]; rfl
        have hde : d = l[e] := by
          rw [← hhead, ← hget]; rfl
        have hne : l[e]? ≠ some c := hbound.resolve_left (by omega)
        intro hdc
        apply hne
        rw [getElem?_pos l e (by omega), ← hde, hdc]
  -- e - i ≥ 1 since i < e
  obtain ⟨m, hm⟩ : ∃ m, e - i = m + 1 := ⟨e - i - 1, by omega⟩
  have hassoc : l.drop i = List.replicate (m + 1) c ++ l.drop e := by
    rw [hdecomp, hm]
  rw [hassoc, runScan_replicate_append m c (l.drop e) hrest, ← hm]

/-- Pure nat-indexed inner search: starting from `j`, walk forward while
    `l[k] == l[i]`, returning the first index where they differ or `n` is reached. -/
def innerSearch (l : List Std.U8) (n i j : ℕ) : ℕ :=
  if n ≤ j then j
  else if l[j]? = l[i]? then innerSearch l n i (j + 1)
  else j

/-- Specification of `innerSearch`: starting the search at index `j` (with
    `j ≤ n`), it returns an index `e` with `j ≤ e ≤ n`; every index in
    `[j, e)` has the same character as `l[i]`; and either `e = n` or the
    character at `e` differs from `l[i]`. -/
theorem innerSearch_spec (l : List Std.U8) (n i j : ℕ) (hjn : j ≤ n) :
    j ≤ innerSearch l n i j ∧ innerSearch l n i j ≤ n ∧
      (∀ k, j ≤ k → k < innerSearch l n i j → l[k]? = l[i]?) ∧
      (innerSearch l n i j = n ∨ l[innerSearch l n i j]? ≠ l[i]?) := by
  unfold innerSearch
  by_cases hnj : n ≤ j
  · simp only [hnj, if_true]
    exact ⟨le_of_eq rfl, hjn, by intro k hk hke; omega, Or.inl (by omega)⟩
  · simp only [hnj, if_false]
    by_cases hc : l[j]? = l[i]?
    · simp only [hc, if_true]
      -- recurse at j+1
      have hrec := innerSearch_spec l n i (j + 1) (by omega)
      obtain ⟨hge, hle, hrun, hbound⟩ := hrec
      refine ⟨by omega, hle, ?_, ?_⟩
      · intro k hk hke
        rcases Nat.lt_or_ge j k with hjk | hjk
        · -- k > j, so j+1 ≤ k < e
          exact hrun k (by omega) hke
        · -- k = j
          have hkeq : k = j := by omega
          subst hkeq
          exact hc
      · exact hbound
    · simp only [hc, if_false]
      -- returns j, and l[j]? ≠ l[i]?
      exact ⟨le_of_eq rfl, by omega, by intro k hk hke; omega, Or.inr hc⟩

/-- Value of `index_usize` for an in-range index. -/
theorem index_usize_of_lt (s : Slice Std.U8) (j : Usize) (h : (j : ℕ) < s.val.length) :
    Slice.index_usize s j = Result.ok (s.val[(j : ℕ)]'(by omega)) := by
  have he : s[j]? = (s.val : List Std.U8)[(j : ℕ)]? := rfl
  unfold Slice.index_usize
  rw [he, getElem?_pos]

/-- Value of `index_usize` for an out-of-range index. -/
theorem index_usize_of_ge (s : Slice Std.U8) (j : Usize) (h : s.val.length ≤ (j : ℕ)) :
    Slice.index_usize s j = Result.fail Error.arrayOutOfBounds := by
  have he : s[j]? = (s.val : List Std.U8)[(j : ℕ)]? := rfl
  have hnone : (s.val : List Std.U8)[(j : ℕ)]? = none := by
    rw [getElem?_neg]
    omega
  unfold Slice.index_usize
  rw [he, hnone]

/-- One unfolding step of the inner search loop. -/
theorem inner_loop_step (s : Slice Std.U8) (n i j : Usize) :
    is_decomposable_loop0_loop0 s n i j =
      Bind.bind (is_decomposable_loop0_loop0.body s n i j) (fun r => match r with
        | ControlFlow.cont x => is_decomposable_loop0_loop0 s n i x
        | ControlFlow.done x => ok x) := by
  rw [is_decomposable_loop0_loop0.eq_def, Aeneas.Std.loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- Evaluating the inner loop body at an in-range start index. -/
theorem inner_loop_body_of_lt (s : Slice Std.U8) (n i j : Usize)
    (hn : (n : ℕ) = s.val.length) (hj : (j : ℕ) < (n : ℕ)) (hi : (i : ℕ) < (n : ℕ)) :
    is_decomposable_loop0_loop0.body s n i j =
      if (s.val[(j : ℕ)]'(by omega)) = (s.val[(i : ℕ)]'(by omega))
      then Bind.bind (j + 1#usize) (fun j1 => ok (ControlFlow.cont j1))
      else ok (ControlFlow.done j) := by
  unfold is_decomposable_loop0_loop0.body
  have hjn : j < n := by rw [UScalar.lt_equiv]; exact hj
  rw [if_pos hjn]
  have hjlt : (j : ℕ) < s.val.length := by omega
  have hilt : (i : ℕ) < s.val.length := by omega
  rw [index_usize_of_lt s j hjlt,
      index_usize_of_lt s i hilt]
  by_cases hc : (s.val[(j : ℕ)]'(by omega)) = (s.val[(i : ℕ)]'(by omega))
  · simp [Bind.bind, hc]
  · simp [Bind.bind, hc]

/-- Evaluating the inner loop body when the start index is out of range. -/
theorem inner_loop_body_of_ge (s : Slice Std.U8) (n i j : Usize)
    (hn : (n : ℕ) = s.val.length) (hj : (n : ℕ) ≤ (j : ℕ)) :
    is_decomposable_loop0_loop0.body s n i j = ok (ControlFlow.done j) := by
  unfold is_decomposable_loop0_loop0.body
  have hjn : ¬ (j < n) := by intro h; rw [UScalar.lt_equiv, hn] at h; omega
  rw [if_neg hjn]

/-- The "next index" value in the cont branch: its `.val` is `(j:ℕ)+1`. -/
theorem next_index_val (j n : Usize) (hjn : (j : ℕ) < (n : ℕ))
    (hnle : (n : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    ∃ k : Usize, (j + 1#usize : Result Usize) = ok k ∧ (k : ℕ) = (j : ℕ) + 1 := by
  refine ⟨Usize.ofNat (j.val + 1) (by omega), ?_, ?_⟩
  · show UScalar.add j (1#usize) = _
    unfold UScalar.add UScalar.tryMk Result.ofOption UScalar.tryMkOpt
    have hb : UScalar.check_bounds UScalarTy.Usize (j.val + (1#usize : Usize).val) = true := by
      unfold UScalar.check_bounds
      rw [decide_eq_true_eq]
      have hv : (1#usize : Usize).val = 1 := by rfl
      rw [hv]
      have h1 := UScalar.hmax j
      have h2 := UScalar.hmax n
      omega
    simp only [hb]
    rfl
  · rfl

/-- The inner loop computes `innerSearch`. -/
theorem inner_loop_eq (s : Slice Std.U8) (n : Usize) (i : Usize)
    (hnle : (n : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (m : ℕ) (j : Usize), (n : ℕ) = s.val.length → (i : ℕ) < (n : ℕ) →
      (j : ℕ) ≤ (n : ℕ) → (n : ℕ) - (j : ℕ) = m →
      ∃ jm : Usize, is_decomposable_loop0_loop0 s n i j = ok jm ∧
        (jm : ℕ) = innerSearch s.val (n : ℕ) (i : ℕ) (j : ℕ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro j hn hi hj hfuel
    rw [inner_loop_step]
    by_cases hjn : (j : ℕ) < (n : ℕ)
    · -- in range: use body_of_lt
      rw [inner_loop_body_of_lt s n i j hn hjn hi]
      by_cases hc : (s.val[(j : ℕ)]'(by omega)) = (s.val[(i : ℕ)]'(by omega))
      · -- chars equal: recurse at j+1
        obtain ⟨k, hk, hkval⟩ := next_index_val j n hjn hnle
        -- convert innerSearch condition getElem?-form to resolved form
        have e1 : (s.val : List Std.U8)[(j : ℕ)]? =
            some (s.val[(j : ℕ)]'(by omega)) := getElem?_pos _ _ (by omega)
        have e2 : (s.val : List Std.U8)[(i : ℕ)]? =
            some (s.val[(i : ℕ)]'(by omega)) := getElem?_pos _ _ (by omega)
        have hcond : (s.val : List Std.U8)[(j : ℕ)]? =
            (s.val : List Std.U8)[(i : ℕ)]? := by
          rw [e1, e2, hc]
        rw [if_pos hc, hk]
        simp only [bind_tc_ok]
        -- apply IH at k with fuel m-1
        have hmk : (n : ℕ) - (k : ℕ) = m - 1 := by omega
        have hm1 : m - 1 < m := by omega
        obtain ⟨jm, hjm_eq, hjm_search⟩ := IH (m - 1) hm1 k hn hi (by omega) hmk
        refine ⟨jm, hjm_eq, ?_⟩
        have hs : innerSearch s.val (n : ℕ) (i : ℕ) (j : ℕ) =
            innerSearch s.val (n : ℕ) (i : ℕ) ((k : ℕ)) := by
          conv_lhs => unfold innerSearch
          rw [if_neg (by omega), if_pos hcond, hkval]
        rw [hjm_search, hs]
      · -- chars differ: done j
        rw [if_neg hc]
        simp only [bind_tc_ok]
        refine ⟨j, rfl, ?_⟩
        have e1 : (s.val : List Std.U8)[(j : ℕ)]? =
            some (s.val[(j : ℕ)]'(by omega)) := getElem?_pos _ _ (by omega)
        have e2 : (s.val : List Std.U8)[(i : ℕ)]? =
            some (s.val[(i : ℕ)]'(by omega)) := getElem?_pos _ _ (by omega)
        have hcond : ¬ ((s.val : List Std.U8)[(j : ℕ)]? = (s.val : List Std.U8)[(i : ℕ)]?) := by
          rw [e1, e2]; simp [hc]
        have hs : innerSearch s.val (n : ℕ) (i : ℕ) (j : ℕ) = (j : ℕ) := by
          conv_lhs => unfold innerSearch
          rw [if_neg (by omega), if_neg hcond]
        rw [hs]
    · -- out of range: j = n, body gives done j
      have hjge : (n : ℕ) ≤ (j : ℕ) := by omega
      rw [inner_loop_body_of_ge s n i j hn hjge, bind_tc_ok]
      refine ⟨j, rfl, ?_⟩
      have hs : innerSearch s.val (n : ℕ) (i : ℕ) (j : ℕ) = (j : ℕ) := by
        unfold innerSearch
        rw [if_pos (by omega)]
      rw [hs]

/-- State update of the outer loop for one run of length `L`. -/
def stepState (L : ℕ) (st : Bool × Bool) : Bool × Bool :=
  let rem := L % 3
  if rem = 1 then (st.1, false)
  else if rem = 2 then (if st.1 then (true, false) else (true, st.2))
  else st

theorem stepState_fst (L : ℕ) (st : Bool × Bool) :
    (stepState L st).1 = (if L % 3 = 1 then st.1 else if L % 3 = 2 then true else st.1) := by
  simp only [stepState]
  by_cases h1 : L % 3 = 1 <;> by_cases h2 : L % 3 = 2 <;>
    by_cases h3 : st.1 = true <;> simp [h1, h2, h3]

theorem stepState_snd (L : ℕ) (st : Bool × Bool) :
    (stepState L st).2 = (if L % 3 = 1 then false else if L % 3 = 2 then (if st.1 then false else st.2) else st.2) := by
  simp only [stepState]
  by_cases h1 : L % 3 = 1 <;> by_cases h2 : L % 3 = 2 <;>
    by_cases h3 : st.1 = true <;> simp [h1, h2, h3]

/-- The pure computation mirroring the outer loop, over a list of run lengths. -/
def foldState : List ℕ → Bool → Bool → Bool × Bool
  | [], have_two, ok1 => (have_two, ok1)
  | L :: rest, have_two, ok1 =>
      foldState rest (stepState L (have_two, ok1)).1 (stepState L (have_two, ok1)).2

/-- The boolean result of the decomposition check for a list of run lengths. -/
def decidableResult (runs : List ℕ) (have_two ok1 : Bool) : Bool :=
  let st := foldState runs have_two ok1
  if st.2 then st.1 else false

/-- Number of run lengths `≡ 2 (mod 3)` in `runs`. -/
def countTwo (runs : List ℕ) : ℕ := runs.countP (fun L => L % 3 = 2)

/-- Bool-valued "has a run of length ≡ 1 mod 3". -/
def hasRemOne (runs : List ℕ) : Bool := decide (∃ L ∈ runs, L % 3 = 1)

theorem hasRemOne_cons (L : ℕ) (rest : List ℕ) :
    hasRemOne (L :: rest) = (decide (L % 3 = 1) || hasRemOne rest) := by
  simp only [hasRemOne, List.mem_cons]
  congr 1
  simp [or_comm]

/-- Bool-valued "has a run of length ≡ 2 mod 3". -/
def hasRemTwo (runs : List ℕ) : Bool := decide (∃ L ∈ runs, L % 3 = 2)

theorem hasRemTwo_cons (L : ℕ) (rest : List ℕ) :
    hasRemTwo (L :: rest) = (decide (L % 3 = 2) || hasRemTwo rest) := by
  simp only [hasRemTwo, List.mem_cons]
  congr 1
  simp [or_comm]

/-- Final `have_two` value as a pure bool function. -/
def finalTwo (runs : List ℕ) (ht : Bool) : Bool :=
  ht || hasRemTwo runs

/-- Final `ok1` value: initial `ho` survives iff no run has length `≡ 1 (mod 3)`
    and the number of runs `≡ 2 (mod 3)` respects the bound set by the initial
    `have_two` flag (`≤ 1` when `ht = false`, `= 0` when `ht = true`). -/
def finalOk (runs : List ℕ) (ht ho : Bool) : Bool :=
  ho && !hasRemOne runs && (countTwo runs ≤ if ht then 0 else 1)

theorem foldState_fst (runs : List ℕ) (ht ho : Bool) :
    (foldState runs ht ho).1 = finalTwo runs ht := by
  induction runs generalizing ht ho with
  | nil =>
      show ht = finalTwo [] ht
      simp [finalTwo, hasRemTwo]
  | cons L rest IH =>
      show (foldState rest (stepState L (ht, ho)).1 (stepState L (ht, ho)).2).1 = _
      rw [IH, stepState_fst]
      simp only [finalTwo, hasRemTwo_cons]
      by_cases h1 : L % 3 = 1
      · simp [h1]
      · by_cases h2 : L % 3 = 2
        · simp [h1, h2]
        · simp [h1, h2]

theorem foldState_snd (runs : List ℕ) (ht ho : Bool) :
    (foldState runs ht ho).2 = finalOk runs ht ho := by
  induction runs generalizing ht ho with
  | nil =>
      show ho = finalOk [] ht ho
      simp only [finalOk, hasRemOne, countTwo]
      simp
  | cons L rest IH =>
      show (foldState rest (stepState L (ht, ho)).1 (stepState L (ht, ho)).2).2 = _
      rw [IH, stepState_snd, stepState_fst]
      simp only [finalOk, hasRemOne_cons, countTwo, List.countP_cons]
      by_cases h1 : L % 3 = 1
      · simp [h1]
      · by_cases h2 : L % 3 = 2
        · -- L ≡ 2: new ho = (if ht then false else ho), new ht = true
          simp only [h1, h2, decide_false, Bool.not_false]
          cases ht <;> cases ho <;> simp <;> omega
        · -- L ≢ 1, ≢ 2: new ho = ho, new ht = ht
          simp only [h1, h2, decide_false, Bool.not_false]
          cases ht <;> cases ho <;> simp

/-- `hasRemTwo` as a count-based existence predicate. -/
theorem hasRemTwo_iff (runs : List ℕ) :
    hasRemTwo runs = true ↔ 1 ≤ countTwo runs := by
  rw [hasRemTwo, countTwo, decide_eq_true_eq, List.one_le_countP_iff]
  simp only [decide_eq_true_eq]

/-- Characterisation of the final result for the standard initial state
    `have_two = false`, `ok1 = true`. -/
theorem decidableResult_iff (runs : List ℕ) :
    decidableResult runs false true = true ↔
      (countTwo runs = 1 ∧ ∀ L ∈ runs, L % 3 ≠ 1) := by
  unfold decidableResult
  have hfst : (foldState runs false true).1 = hasRemTwo runs := by
    rw [foldState_fst]; simp [finalTwo, hasRemTwo]
  have hsnd : (foldState runs false true).2 = ((!hasRemOne runs) && decide (countTwo runs ≤ 1)) := by
    rw [foldState_snd]; rfl
  show (if (foldState runs false true).2 = true then (foldState runs false true).1 else false) = true ↔ _
  rw [hfst, hsnd]
  by_cases h1 : hasRemOne runs = true
  · -- there is a run ≡ 1 mod 3: result false, RHS false
    have hex : ∃ L ∈ runs, L % 3 = 1 := by
      simpa [hasRemOne] using h1
    rw [h1]
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [false_iff]
    rintro ⟨_, hne⟩
    exact hne hex.choose hex.choose_spec.1 hex.choose_spec.2
  · -- no run ≡ 1 mod 3
    have hno : ∀ L ∈ runs, L % 3 ≠ 1 := by
      intro L hL hL1
      apply h1
      simp only [hasRemOne, decide_eq_true_eq]
      exact ⟨L, hL, hL1⟩
    have h1' : hasRemOne runs = false := by simp [h1]
    rw [h1']
    simp only [Bool.not_false, Bool.true_and, Bool.not_false]
    -- goal: (decide (countTwo ≤ 1) = true → hasRemTwo = true) style if
    by_cases hc : countTwo runs ≤ 1
    · rw [if_pos (by rw [decide_eq_true_eq]; exact hc)]
      rw [hasRemTwo_iff]
      constructor
      · intro h; exact ⟨by omega, hno⟩
      · rintro ⟨h, _⟩; omega
    · rw [if_neg (by rw [decide_eq_true_eq]; exact hc)]
      simp only [Bool.false_eq_true]
      rw [false_iff]
      rintro ⟨h, _⟩; omega

/-- One unfolding step of the outer loop. -/
theorem outer_loop_step (s : Slice Std.U8) (n : Usize) (ht ho : Bool) (i : Usize) :
    is_decomposable_loop0 s n ht ho i =
      Bind.bind (is_decomposable_loop0.body s n ht ho i) (fun r => match r with
        | ControlFlow.cont (a, b, c) => is_decomposable_loop0 s n a b c
        | ControlFlow.done x => ok x) := by
  rw [is_decomposable_loop0.eq_def, Aeneas.Std.loop.eq_def]
  congr 1
  funext r
  cases r <;> rfl

/-- The outer loop body, when the index is in range, returns `cont` with the
    updated state and next index `i + 1`. -/
theorem outer_loop_body_of_lt (s : Slice Std.U8) (n : Usize) (ht ho : Bool) (i : Usize)
    (hn : (n : ℕ) = s.val.length) (hi : (i : ℕ) < (n : ℕ)) :
    is_decomposable_loop0.body s n ht ho i =
      Bind.bind (i + 1#usize : Result Usize) (fun j =>
        Bind.bind (is_decomposable_loop0_loop0 s n i j) (fun j1 =>
          Bind.bind (j1 - i) (fun run_len =>
            Bind.bind (run_len % 3#usize : Result Usize) (fun rem =>
              if rem = 1#usize then ok (ControlFlow.cont (ht, false, j1))
              else if rem = 2#usize then
                if ht then ok (ControlFlow.cont (ht, false, j1))
                else ok (ControlFlow.cont (true, ho, j1))
              else ok (ControlFlow.cont (ht, ho, j1)))))) := by
  unfold is_decomposable_loop0.body
  have hin : i < n := by rw [UScalar.lt_equiv]; exact hi
  rw [if_pos hin]
  rfl

/-- The outer loop body, when the index is out of range, returns `done`. -/
theorem outer_loop_body_of_ge (s : Slice Std.U8) (n : Usize) (ht ho : Bool) (i : Usize)
    (hn : (n : ℕ) ≤ (i : ℕ)) :
    is_decomposable_loop0.body s n ht ho i = ok (ControlFlow.done (ht, ho)) := by
  unfold is_decomposable_loop0.body
  have hin : ¬ (i < n) := by intro h; rw [UScalar.lt_equiv] at h; omega
  rw [if_neg hin]

/-- Characterisation of the outer loop: starting from index `i`, the loop
    computes `foldState` over the run lengths of the suffix `s.val.drop i`. -/
theorem outer_loop_eq (s : Slice Std.U8) (n : Usize) (hnle : (n : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    ∀ (fuel : ℕ) (ht ho : Bool) (i : Usize), (n : ℕ) = s.val.length → (n : ℕ) - (i : ℕ) = fuel →
      is_decomposable_loop0 s n ht ho i = ok (foldState (RunLens (s.val.drop (i : ℕ))) ht ho) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel IH =>
    intro ht ho i hn hfuel
    by_cases hin : (i : ℕ) < (n : ℕ)
    · -- in range: one step
      rw [outer_loop_step, outer_loop_body_of_lt s n ht ho i hn hin]
      -- next index j = i + 1
      have hjn : (i : ℕ) + 1 ≤ (n : ℕ) := by omega
      obtain ⟨j, hj_eq, hjval⟩ := next_index_val i n hin hnle
      -- inner loop computes innerSearch, giving end index e
      have hnlen : (n : ℕ) = s.val.length := hn
      obtain ⟨jm, hjm_eq, hjm_search⟩ :=
        inner_loop_eq s n i hnle ((n : ℕ) - ((i : ℕ) + 1)) j hnlen hin (by omega) (by omega)
      rw [hjval] at hjm_search
      set e : ℕ := innerSearch s.val (n : ℕ) (i : ℕ) ((i : ℕ) + 1) with he_def
      -- e ≥ i + 1 and e ≤ n
      obtain ⟨he_ge, he_le, _hrun, _hbound⟩ :=
        innerSearch_spec s.val (n : ℕ) (i : ℕ) ((i : ℕ) + 1) (by omega)
      -- the subtraction j1 - i  with j1 = jm, jm.val = e
      have hni : ¬ ((jm : ℕ) < (i : ℕ)) := by rw [hjm_search]; omega
      obtain ⟨c, hc_eq, hcval⟩ := usub_value jm i hni
      -- c.val = e - i
      -- the mod by 3
      have hd3 : ((3#usize : Usize) : ℕ) ≠ 0 := by decide
      obtain ⟨d, hd_eq, hdval⟩ := umod_value c (3#usize) hd3
      -- d.val = (e - i) % 3
      -- Now rewrite the bind chain
      rw [hj_eq]
      simp only [bind_tc_ok]
      rw [hjm_eq]
      simp only [bind_tc_ok]
      rw [hc_eq]
      simp only [bind_tc_ok]
      rw [hd_eq]
      simp only [bind_tc_ok]
      -- the if on rem = d
      -- establish the cont tuple equals stepState
      have hrunlen : (c : ℕ) = e - i := by rw [hcval, hjm_search]
      have h3val : ((3#usize : Usize) : ℕ) = 3 := by rfl
      have hrem : (d : ℕ) = (e - i) % 3 := by
        rw [hdval, hcval, hjm_search, h3val]
      -- recurse via IH at jm with the transitioned state, fuel n - e
      have hfuel_lt : (n : ℕ) - (jm : ℕ) < fuel := by
        rw [hjm_search]; omega
      have hrec := IH ((n : ℕ) - (jm : ℕ)) hfuel_lt
        (stepState (e - i) (ht, ho)).1 (stepState (e - i) (ht, ho)).2 jm hn rfl
      -- compute the if-branches: the cont tuple matches stepState
      have htuple :
          (if (d : Usize) = 1#usize then (ok (ControlFlow.cont (ht, false, jm) :
              ControlFlow (Bool × Bool × Usize) (Bool × Bool)) :
              Result (ControlFlow (Bool × Bool × Usize) (Bool × Bool)))
           else if (d : Usize) = 2#usize then
             (if ht then (ok (ControlFlow.cont (ht, false, jm) :
                 ControlFlow (Bool × Bool × Usize) (Bool × Bool)) :
                 Result (ControlFlow (Bool × Bool × Usize) (Bool × Bool)))
              else (ok (ControlFlow.cont (true, ho, jm) :
                 ControlFlow (Bool × Bool × Usize) (Bool × Bool)) :
                 Result (ControlFlow (Bool × Bool × Usize) (Bool × Bool))))
           else (ok (ControlFlow.cont (ht, ho, jm) :
                 ControlFlow (Bool × Bool × Usize) (Bool × Bool)) :
                 Result (ControlFlow (Bool × Bool × Usize) (Bool × Bool)))) =
          (ok (ControlFlow.cont ((stepState (e - i) (ht, ho)).1,
                            (stepState (e - i) (ht, ho)).2, jm) :
             ControlFlow (Bool × Bool × Usize) (Bool × Bool)) :
             Result (ControlFlow (Bool × Bool × Usize) (Bool × Bool))) := by
        have hrem3 : (d : ℕ) = (e - i) % 3 := hrem
        by_cases h1 : (e - i) % 3 = 1
        · have hd1 : (d : Usize) = 1#usize := by
            rw [UScalar.val_eq_imp_iff]; show (d:ℕ) = ((1#usize : Usize):ℕ); rw [hrem3, h1]; rfl
          rw [if_pos hd1]
          have hfst : (stepState (e - i) (ht, ho)).1 = ht := by
            rw [stepState_fst]; simp [h1]
          have hsnd : (stepState (e - i) (ht, ho)).2 = false := by
            rw [stepState_snd]; simp [h1]
          rw [hfst, hsnd]
        · by_cases h2 : (e - i) % 3 = 2
          · have hd2 : (d : Usize) = 2#usize := by
              rw [UScalar.val_eq_imp_iff]; show (d:ℕ) = ((2#usize : Usize):ℕ); rw [hrem3, h2]; rfl
            have hdne1 : (d : Usize) ≠ 1#usize := by
              rw [Ne, UScalar.val_eq_imp_iff]; intro h
              apply h1; have h' : (d:ℕ) = 1 := h; omega
            rw [if_neg hdne1, if_pos hd2]
            cases ht with
            | true =>
                have hfst : (stepState (e - i) (true, ho)).1 = true := by
                  rw [stepState_fst]; simp [h2]
                have hsnd : (stepState (e - i) (true, ho)).2 = false := by
                  rw [stepState_snd]; simp [h2]
                rw [hfst, hsnd]; simp
            | false =>
                have hfst : (stepState (e - i) (false, ho)).1 = true := by
                  rw [stepState_fst]; simp [h2]
                have hsnd : (stepState (e - i) (false, ho)).2 = ho := by
                  rw [stepState_snd]; simp [h2]
                rw [hfst, hsnd]; simp
          · have hdne1 : (d : Usize) ≠ 1#usize := by
              rw [Ne, UScalar.val_eq_imp_iff]; intro h
              apply h1; have h' : (d:ℕ) = 1 := h; omega
            have hne2 : (d : Usize) ≠ 2#usize := by
              rw [Ne, UScalar.val_eq_imp_iff]; intro h
              apply h2; have h' : (d:ℕ) = 2 := h; omega
            rw [if_neg hdne1, if_neg hne2]
            have hfst : (stepState (e - i) (ht, ho)).1 = ht := by
              rw [stepState_fst]; simp [h1, h2]
            have hsnd : (stepState (e - i) (ht, ho)).2 = ho := by
              rw [stepState_snd]; simp [h1, h2]
            rw [hfst, hsnd]
      -- replace the if-then-else cont by the stepState cont, then reduce the match
      rw [htuple]
      simp only [bind_tc_ok]
      -- goal now: is_decomposable_loop0 s n stepState.1 stepState.2 jm = ok (foldState ... ht ho)
      rw [hrec]
      -- foldState over the run list: split the head run
      have hlist : RunLens (s.val.drop (i : ℕ)) =
          (e - i) :: RunLens (s.val.drop e) := by
        apply runRun_decomp s.val (i : ℕ) e (s.val[(i:ℕ)]'(by omega))
        · omega
        · omega
        · omega
        · intro k hk hke
          rcases Nat.lt_or_ge i k with hlt | hge
          · have hr := _hrun k hlt hke
            rw [getElem?_pos s.val (i : ℕ) (by omega)] at hr
            exact hr
          · have hki : k = i := by omega
            subst hki
            exact getElem?_pos s.val (i : ℕ) (by omega)
        · rw [he_def]
          rcases _hbound with hb | hb
          · exact Or.inl (by rw [hb, hn])
          · refine Or.inr ?_
            rcases Nat.lt_or_ge e (s.val.length) with he_lt | he_ge
            · -- e in range: from hcontra, s.val[e] = s.val[i], so l[e]? = l[i]?
              intro hcontra
              apply hb
              have hpos : (s.val : List Std.U8)[e]? = some (s.val[e]'he_lt) :=
                getElem?_pos (s.val : List Std.U8) e he_lt
              have hpos2 : (s.val : List Std.U8)[(i:ℕ)]? = some (s.val[(i:ℕ)]'(by omega)) :=
                getElem?_pos (s.val : List Std.U8) (i:ℕ) (by omega)
              show (s.val : List Std.U8)[e]? = (s.val : List Std.U8)[(i:ℕ)]?
              rw [hpos2, ← hcontra, hpos]
            · -- e out of range: s.val[e]? = none ≠ some _
              intro hcontra
              apply hb
              have hneg : (s.val : List Std.U8)[e]? = none :=
                getElem?_neg (s.val : List Std.U8) e (by omega)
              rw [hneg] at hcontra
              exact absurd hcontra (by simp)
      -- drop jm = drop e since jm.val = e
      have hdropjm : s.val.drop (jm : ℕ) = s.val.drop e := by
        congr 1
      rw [hlist, hdropjm]
      -- foldState ((e-i)::rest) ht ho definitionally reduces to foldState rest stepState
      rfl
    · -- out of range: i ≥ n, drop i = [], foldState [] = (ht,ho)
      have hge : (n : ℕ) ≤ (i : ℕ) := by omega
      rw [outer_loop_step s n ht ho i, outer_loop_body_of_ge s n ht ho i hge]
      have hdrop : s.val.drop (i : ℕ) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [hdrop]
      simp only [bind_tc_ok]
      rfl

/-- Characterisation of `is_decomposable` in terms of `decidableResult`
    over the run lengths of the whole string. -/
theorem is_decomposable_eq_decidableResult (s : Slice Std.U8)
    (hnle : (s.val.length : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    Aegis.IsDecomposable.is_decomposable s =
      ok (decidableResult (RunLens s.val) false true) := by
  -- unfold is_decomposable
  have hlen : ((Slice.len s : Std.Usize) : ℕ) = s.val.length := rfl
  have heq := outer_loop_eq s (Slice.len s) hnle (s.val.length) false true 0#usize hlen rfl
  -- loop0 at i=0, fuel = n
  change (do
        let n := Slice.len s
        let (have_two, ok1) ← is_decomposable_loop0 s n false true 0#usize
        if ok1 then ok have_two else ok false) = _
  simp only []
  rw [heq]
  simp only [bind_tc_ok]
  -- drop 0 = id
  have hdrop0 : s.val.drop ((0#usize : Usize):ℕ) = s.val := by
    simp
  rw [hdrop0]
  -- the if-then-else matches decidableResult
  show (if (foldState (RunLens s.val) false true).2 = true
        then ok (foldState (RunLens s.val) false true).1 else ok false) = _
  by_cases h : (foldState (RunLens s.val) false true).2 = true <;>
    simp [decidableResult, h]

/-- Final bridge: the decomposition result is `true` iff exactly one run has
    length `≡ 2 (mod 3)` and none has length `≡ 1 (mod 3)`. -/
theorem decidableResult_eq_spec (s : Slice Std.U8)
    (hnle : (s.val.length : ℕ) ≤ UScalar.cMax UScalarTy.Usize) :
    (Aegis.IsDecomposable.is_decomposable s = ok true) ↔
      ((RunLens s.val).countP (fun L => L % 3 == 2) = 1 ∧
        ∀ L ∈ RunLens s.val, L % 3 = 2 ∨ L % 3 = 0) := by
  rw [is_decomposable_eq_decidableResult s hnle, Result.ok.injEq]
  rw [decidableResult_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · -- countP (L % 3 == 2) = countTwo (L % 3 = 2)
      show (RunLens s.val).countP (fun L => L % 3 == 2) = 1
      have : (RunLens s.val).countP (fun L => L % 3 == 2) = countTwo (RunLens s.val) := by
        rfl
      rw [this]; exact h1
    · intro L hL
      have := h2 L hL
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show countTwo (RunLens s.val) = 1
      have hcp : countTwo (RunLens s.val) =
          (RunLens s.val).countP (fun L => L % 3 == 2) := by
        unfold countTwo
        congr 1
      rw [hcp]; exact h1
    · intro L hL
      have := h2 L hL
      omega

end AegisSpec.IsDecomposable.Characterization

end -- Aegis.Decomposable

/-!
# Specifications of `Aegis.IsDecomposable.is_decomposable`

LeetCode problem `check-if-string-is-decomposable-into-value-equal-substrings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsDecomposable

  def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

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
    have hnle : (s.val.length : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
      have hmax : (1000 : ℕ) ≤ UScalar.cMax UScalarTy.Usize := by
        have hv : UScalar.cMax UScalarTy.Usize = 4294967295 := by rfl
        rw [hv]; norm_num
      omega
    have key := Characterization.decidableResult_eq_spec s hnle
    intro r hr
    rw [hr, Result.ok.injEq] at key
    exact key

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
    sorry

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
