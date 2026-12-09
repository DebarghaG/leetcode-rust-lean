import Aegis.Check.Code.Funs
import Aeneas

/-
Proof of `spec_3` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Check.Code.Spec3

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.Check


theorem check_loop_eta (nums : Slice Std.I64) (n : Std.Usize) (x : Std.I64 × Std.Usize) :
    check_loop nums n x.1 x.2 =
      loop (fun y => match y with
        | (c, j) => check_loop.body nums n c j) x := by
  cases x with
  | mk c j => rfl

theorem check_loop_step (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize) :
    check_loop nums n cnt i =
      (do let r ← (match (cnt, i) with
            | (cnt1, i1) => check_loop.body nums n cnt1 i1)
          match r with
            | cont x => loop (fun y => match y with
                | (c, j) => check_loop.body nums n c j) x
            | done x => ok x) := by
  rw [check_loop.eq_1, Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  match r with
  | cont x => rfl
  | done x => rfl

/-- Recursive descent counter from index `i` up to `n`, for a boolean predicate `p`. -/
def descAux (p : ℕ → Bool) (n : ℕ) (i : ℕ) : ℤ :=
  if i < n then (if p i then (1 : ℤ) else 0) + descAux p n (i + 1) else 0
  termination_by n - i
  decreasing_by omega

theorem descAux_eq_countP (p : ℕ → Bool) (n : ℕ) :
    ∀ (fuel i : ℕ), n - i ≤ fuel →
      descAux p n i = ((List.range n).drop i).countP p := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hfal
    have hin : n ≤ i := by omega
    unfold descAux
    rw [if_neg (by omega : ¬ i < n)]
    rw [List.drop_eq_nil_of_le (by rw [List.length_range]; omega)]
    simp
  | succ fuel ih =>
    intro i hfal
    rcases lt_or_ge i n with hlt | hge
    · have hrec : descAux p n i =
          (if p i then (1 : ℤ) else 0) + descAux p n (i + 1) := by
        conv_lhs => unfold descAux
        rw [if_pos hlt]
      rw [hrec]
      have hdrop : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
        have hi : i < (List.range n).length := by rw [List.length_range]; exact hlt
        rw [List.drop_eq_getElem_cons hi]
        congr 1
        rw [List.getElem_range]
      rw [hdrop, List.countP_cons]
      have hih := ih (i + 1) (by omega)
      rw [hih]
      by_cases hp : p i
      · simp [hp]; ring
      · simp [hp]
    · have hin : n ≤ i := hge
      unfold descAux
      rw [if_neg (by omega : ¬ i < n)]
      rw [List.drop_eq_nil_of_le (by rw [List.length_range]; omega)]
      simp

/-- The boolean predicate that drives the increment decision in `check_loop.body`
    at index `j`, phrased on the raw array values. -/
def bodyPred (nums : Slice Std.I64) (n : Std.Usize) (j : ℕ) : Bool :=
  match nums.val[j]?, nums.val[((j + 1) % n.val)]? with
  | some a, some b => decide (a > b)
  | _, _ => false

/-- Usize successor mod, as a natural number. -/
-- body in negative case
theorem check_loop_body_neg (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize)
    (hi : ¬ i < n) :
    check_loop.body nums n cnt i = ok (done cnt) := by
  unfold check_loop.body
  simp only [hi, if_false]

/-- Usize successor in the Result monad, under a valid bound. -/
theorem uscalar_add_one (x : Std.Usize) (hx : x.val + 1 < 2 ^ System.Platform.numBits) :
    (x + 1#usize : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (Std.UScalar.ofNatCore (x.val + 1) (by
          show x.val + 1 < 2 ^ Std.UScalarTy.Usize.numBits
          exact hx)) := by
  show Std.UScalar.tryMk Std.UScalarTy.Usize (x.val + 1) = _
  unfold Std.UScalar.tryMk Std.UScalar.tryMkOpt Std.UScalar.check_bounds
  rw [dif_pos (by rw [decide_eq_true_eq]; exact hx)]
  rfl

/-- Every Usize value is below the word-size bound. -/
theorem uscalar_val_lt (b : Std.Usize) : b.val < 2 ^ System.Platform.numBits := by
  show b.bv.toNat < 2 ^ System.Platform.numBits
  exact BitVec.toNat_lt_twoPow_of_le (le_refl _)

/-- Usize mod in the Result monad, when the divisor is nonzero. -/
theorem uscalar_mod (a b : Std.Usize) (hb : b.val ≠ 0) :
    (a % b : Result (Std.UScalar Std.UScalarTy.Usize))
      = ok (⟨a.val % b.val, by
          show a.val % b.val < 2 ^ Std.UScalarTy.Usize.numBits
          exact lt_of_lt_of_le (Nat.mod_lt a.val (Nat.pos_of_ne_zero hb)) (le_of_lt (uscalar_val_lt b))⟩) := by
  show Std.UScalar.rem a b = _
  unfold Std.UScalar.rem
  rw [if_pos (by simp [hb])]
  rfl

/-- `index_usize` reduces to `ok` when the index is in bounds. -/
theorem index_usize_ok (v : Slice Std.I64) (i : Std.Usize) (hi : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]) := by
  unfold Slice.index_usize
  have hb : (i.val : ℕ) < (↑v : List Std.I64).length := hi
  have hget : v[i]? = some ((↑v : List Std.I64)[i.val]) :=
    List.getElem?_eq_getElem hb
  rw [hget]

/-- The value fetched at an in-range Usize index. -/
def idxV (nums : Slice Std.I64) (i : Std.Usize) : Std.I64 :=
  if h : i.val < nums.val.length then nums.val[i.val]'h else ⟨0, by simp⟩

/-- The successor index, as a Usize, wrapping mod `n` (using `max n 1` so the
    modulus is always positive). -/
def nextU (i : Std.Usize) (n : Std.Usize) : Std.Usize :=
  ⟨(i.val + 1) % (max n.val 1), by
    have h1 : (i.val + 1) % (max n.val 1) < max n.val 1 := Nat.mod_lt _ (by positivity)
    have hn : n.val < 2 ^ Std.UScalarTy.Usize.numBits := uscalar_val_lt n
    have hnb : (1 : ℕ) ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.one_le_two_pow
    have : max n.val 1 ≤ 2 ^ Std.UScalarTy.Usize.numBits := by omega
    omega⟩

theorem nextU_val (i : Std.Usize) (n : Std.Usize) :
    (nextU i n).val = (i.val + 1) % (max n.val 1) := rfl

/-- Comparison on I64 relates to ℤ. -/
theorem i64_le_one (v : Std.I64) : v ≤ (1#i64 : Std.I64) ↔ ((v : ℤ) ≤ 1) := by
  rfl

/-- The result value of `a + b` in the Result-lifted I64 arithmetic. -/
theorem i64_add_eq (a b : Std.I64)
    (h : -2^(64-1) ≤ (a:ℤ)+(b:ℤ) ∧ (a:ℤ)+(b:ℤ) < 2^(64-1)) :
    (a + b : Result Std.I64)
      = ok (Aeneas.Std.IScalar.ofIntCore ((a:ℤ)+(b:ℤ)) h) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  rw [dif_pos (by rw [decide_eq_true_eq]; exact h)]
  rfl

/-- Value of an added I64 pair, when the sum stays in the I64 range. -/
theorem i64_add_one_eq (cnt : Std.I64)
    (h : -2^(64-1) ≤ (cnt:ℤ)+1 ∧ (cnt:ℤ)+1 < 2^(64-1)) :
    (cnt + 1#i64 : Result Std.I64)
      = ok (Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1) h) := by
  have := i64_add_eq cnt (1#i64) (by
    simpa using h)
  simpa using this

/-- The descent predicate value at index `i`, phrased on fetched array values. -/
theorem idxV_eq (nums : Slice Std.I64) (i : Std.Usize) (hi : i.val < nums.val.length) :
    idxV nums i = nums.val[i.val] := by
  unfold idxV
  rw [dif_pos hi]

/-- Value of the Usize successor of `i` mod `n`, as a Usize. -/
def succUOf (i : Std.Usize) (n : Std.Usize) (hi : i < n) : Std.Usize :=
  Std.UScalar.ofNatCore (i.val + 1) (by
    have hn : n.val < 2 ^ Std.UScalarTy.Usize.numBits := uscalar_val_lt n
    have hin : i.val < n.val := hi
    omega)

theorem succUOf_val (i : Std.Usize) (n : Std.Usize) (hi : i < n) :
    (succUOf i n hi).val = i.val + 1 := rfl

/-- Positive branch of `check_loop.body`, non-descent case. -/
theorem check_loop_body_pos_none (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64)
    (i : Std.Usize) (hi : i < n)
    (hlen : n.val ≤ nums.val.length) (hn1 : 1 ≤ n.val)
    (hnone : ¬ (idxV nums i > idxV nums (nextU i n))) :
    check_loop.body nums n cnt i
      = ok (cont (cnt, succUOf i n hi)) := by
  have hin : i.val < nums.val.length := lt_of_lt_of_le hi hlen
  have hmaxeq : max n.val 1 = n.val := by omega
  have hnextval : (nextU i n).val = (i.val + 1) % n.val := by
    rw [nextU_val, hmaxeq]
  have hnext : (nextU i n).val < nums.val.length := by
    rw [hnextval]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlen
  have hnne : n.val ≠ 0 := by omega
  -- reductions of each operation
  have hi' : i.val < n.val := hi
  have e1 : (i + 1#usize : Result Std.Usize) = ok (succUOf i n hi) := by
    have hb : i.val + 1 < 2 ^ System.Platform.numBits := by
      have := uscalar_val_lt n; have := uscalar_val_lt i; omega
    rw [uscalar_add_one i hb]; rfl
  have e2 : (succUOf i n hi % n : Result Std.Usize) = ok (nextU i n) := by
    rw [uscalar_mod (succUOf i n hi) n hnne]
    congr 1
    apply UScalar.val_eq_imp_iff.mpr
    show (succUOf i n hi).val % n.val = (nextU i n).val
    rw [hnextval, succUOf_val]
  have e3 : Slice.index_usize nums i = ok (nums.val[i.val]) :=
    index_usize_ok nums i hin
  have e4 : Slice.index_usize nums (nextU i n) = ok (nums.val[(nextU i n).val]) :=
    index_usize_ok nums (nextU i n) hnext
  have hcond : (nums.val[i.val] > nums.val[(nextU i n).val]) = false := by
    have hi2 : idxV nums i = nums.val[i.val] := idxV_eq nums i hin
    have hi3 : idxV nums (nextU i n) = nums.val[(nextU i n).val] :=
      idxV_eq nums (nextU i n) hnext
    rw [hi2, hi3] at hnone
    simpa using hnone
  unfold check_loop.body
  rw [if_pos hi, e1]
  rw [bind_ok, e2, bind_ok, e3, bind_ok, e4, bind_ok]
  rw [if_neg (by simpa using hcond : ¬ (nums.val[i.val] > nums.val[(nextU i n).val]))]
  rw [bind_ok]

/-- Positive branch of `check_loop.body`, descent case. -/
theorem check_loop_body_pos_descent (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64)
    (i : Std.Usize) (hi : i < n)
    (hlen : n.val ≤ nums.val.length) (hn1 : 1 ≤ n.val)
    (hcnt : -(2^(64-1)) ≤ (cnt:ℤ) ∧ (cnt:ℤ)+1 < 2^(64-1))
    (hdesc : idxV nums i > idxV nums (nextU i n)) :
    check_loop.body nums n cnt i
      = ok (cont (Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1)
                    (by have hb : IScalarTy.I64.numBits = 64 := rfl; rw [hb]; constructor <;> linarith [hcnt.1, hcnt.2]),
                  succUOf i n hi)) := by
  have hin : i.val < nums.val.length := lt_of_lt_of_le hi hlen
  have hmaxeq : max n.val 1 = n.val := by omega
  have hnextval : (nextU i n).val = (i.val + 1) % n.val := by
    rw [nextU_val, hmaxeq]
  have hnext : (nextU i n).val < nums.val.length := by
    rw [hnextval]; exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlen
  have hnne : n.val ≠ 0 := by omega
  have hi' : i.val < n.val := hi
  have e1 : (i + 1#usize : Result Std.Usize) = ok (succUOf i n hi) := by
    have hb : i.val + 1 < 2 ^ System.Platform.numBits := by
      have := uscalar_val_lt n; have := uscalar_val_lt i; omega
    rw [uscalar_add_one i hb]; rfl
  have e2 : (succUOf i n hi % n : Result Std.Usize) = ok (nextU i n) := by
    rw [uscalar_mod (succUOf i n hi) n hnne]
    congr 1
    apply UScalar.val_eq_imp_iff.mpr
    show (succUOf i n hi).val % n.val = (nextU i n).val
    rw [hnextval, succUOf_val]
  have e3 : Slice.index_usize nums i = ok (nums.val[i.val]) :=
    index_usize_ok nums i hin
  have e4 : Slice.index_usize nums (nextU i n) = ok (nums.val[(nextU i n).val]) :=
    index_usize_ok nums (nextU i n) hnext
  have hcond : (nums.val[i.val] > nums.val[(nextU i n).val]) = true := by
    have hi2 : idxV nums i = nums.val[i.val] := idxV_eq nums i hin
    have hi3 : idxV nums (nextU i n) = nums.val[(nextU i n).val] :=
      idxV_eq nums (nextU i n) hnext
    rw [hi2, hi3] at hdesc
    simpa using hdesc
  unfold check_loop.body
  rw [if_pos hi, e1]
  rw [bind_ok, e2, bind_ok, e3, bind_ok, e4, bind_ok]
  rw [if_pos (by simpa using hcond : (nums.val[i.val] > nums.val[(nextU i n).val]))]
  rw [i64_add_one_eq cnt (by constructor <;> linarith [hcnt.1, hcnt.2])]
  rw [bind_ok]

/-- `bodyPred` at an in-range index equals the decision on the `idxV` comparison. -/
theorem bodyPred_eq_decide (nums : Slice Std.I64) (n : Std.Usize) (i : Std.Usize)
    (hi : i.val < n.val) (hlen : n.val ≤ nums.val.length) :
    bodyPred nums n i.val = decide (idxV nums i > idxV nums (nextU i n)) := by
  have hin : i.val < nums.val.length := lt_of_lt_of_le hi hlen
  have hnne : n.val ≠ 0 := by omega
  have hmodlt : (i.val + 1) % n.val < nums.val.length :=
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlen
  have hi2 : idxV nums i = nums.val[i.val] := idxV_eq nums i hin
  have hnextval : (nextU i n).val = (i.val + 1) % n.val := by
    have hmaxeq : max n.val 1 = n.val := by omega
    rw [nextU_val, hmaxeq]
  have hi3 : idxV nums (nextU i n) = nums.val[(i.val + 1) % n.val] := by
    rw [idxV_eq nums (nextU i n) (by rw [hnextval]; exact hmodlt)]
    congr 1
  have hgeti : nums.val[i.val]? = some nums.val[i.val] := List.getElem?_eq_getElem hin
  have hgetn : nums.val[(i.val + 1) % n.val]? = some nums.val[(i.val + 1) % n.val] :=
    List.getElem?_eq_getElem hmodlt
  unfold bodyPred
  rw [hi2, hi3, hgeti, hgetn]

/-- `descAux` is non-negative: it counts descent positions. -/
theorem descAux_nonneg (p : ℕ → Bool) (n : ℕ) :
    ∀ (fuel i : ℕ), n - i ≤ fuel → 0 ≤ descAux p n i := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hfal
    unfold descAux
    rw [if_neg (by omega : ¬ i < n)]
  | succ fuel ih =>
    intro i hfal
    unfold descAux
    rcases lt_or_ge i n with hlt | hge
    · rw [if_pos hlt]
      have hrec : 0 ≤ descAux p n (i + 1) := ih (i + 1) (by omega)
      split <;> linarith
    · rw [if_neg (by omega : ¬ i < n)]

/-- The numeric value carried by `check_loop` at fuel exhaustion equals the
    descent count computed by `descAux`. -/
theorem check_loop_value (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64)
    (i : Std.Usize) (fuel : ℕ) (hlen : n.val ≤ nums.val.length)
    (hfuel : n.val - i.val ≤ fuel) (hi : i.val ≤ n.val)
    (hcnt0 : 0 ≤ (cnt:ℤ)) (hcntle : (cnt:ℤ) ≤ (n.val:ℤ)) (hn100 : n.val ≤ 100)
    (hcntub : (cnt:ℤ) + descAux (bodyPred nums n) n.val i.val ≤ n.val) :
    ∃ v : Std.I64, check_loop nums n cnt i = ok v ∧
      (v : ℤ) = (cnt : ℤ) + descAux (bodyPred nums n) n.val i.val := by
  induction fuel generalizing cnt i with
  | zero =>
    -- n.val - i.val ≤ 0, and i.val ≤ n.val, so i.val = n.val
    have hieq : i.val = n.val := by omega
    have hinotlt : ¬ i < n := by
      intro h
      have : i.val < n.val := h
      omega
    have hbody : check_loop.body nums n cnt i = ok (done cnt) :=
      check_loop_body_neg nums n cnt i hinotlt
    refine ⟨cnt, ?_, ?_⟩
    · rw [check_loop_step]
      dsimp only
      rw [hbody, bind_ok]
    · have hzero : descAux (bodyPred nums n) n.val i.val = 0 := by
        unfold descAux
        rw [if_neg (by omega : ¬ i.val < n.val)]
      rw [hzero]; simp
  | succ fuel ih =>
    set p := bodyPred nums n with hp
    rcases lt_or_eq_of_le hi with hlt | heq
    · -- i.val < n.val : positive body branch
      have hbig1 : (101 : ℤ) < 2 ^ (64 - 1) := by norm_num
      have hbig2 : (-2 ^ (64 - 1) : ℤ) ≤ 1 := by nlinarith [hbig1]
      have hnne : n.val ≠ 0 := by omega
      have hin : i.val < nums.val.length := lt_of_lt_of_le hlt hlen
      have hnlt : (nextU i n).val < nums.val.length := by
        have hmaxeq : max n.val 1 = n.val := by omega
        rw [nextU_val, hmaxeq]
        exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlen
      have hi2 : idxV nums i = nums.val[i.val] := idxV_eq nums i hin
      have hi3 : idxV nums (nextU i n) = nums.val[(nextU i n).val] := idxV_eq nums (nextU i n) hnlt
      have hnextval : (nextU i n).val = (i.val + 1) % n.val := by
        have hmaxeq : max n.val 1 = n.val := by omega
        rw [nextU_val, hmaxeq]
      -- succUOf facts
      have hsuccval : (succUOf i n hlt).val = i.val + 1 := succUOf_val i n hlt
      have hsuccle : (succUOf i n hlt).val ≤ n.val := by rw [hsuccval]; omega
      have hsuccfuel : n.val - (succUOf i n hlt).val ≤ fuel := by
        rw [hsuccval]; omega
      -- recursion hypotheses for the next step
      have hrec0 : ∀ (cnt' : Std.I64), (0 : ℤ) ≤ (cnt' : ℤ) →
          (cnt' : ℤ) + descAux p n.val (succUOf i n hlt).val ≤ n.val →
          ∃ v, check_loop nums n cnt' (succUOf i n hlt) = ok v ∧
            (v : ℤ) = (cnt' : ℤ) + descAux p n.val (succUOf i n hlt).val := by
        intro cnt' hc0 hcu
        refine ih cnt' (succUOf i n hlt) hsuccfuel hsuccle hc0 ?_ hcu
        -- ↑cnt' ≤ ↑↑n : cnt' = ofIntCore(cnt+1) but here generic cnt'; use descAux nonneg
        -- We only have hcu : ↑cnt' + descAux p n succ ≤ ↑↑n and descAux ≥ 0
        have hnn : (0:ℤ) ≤ descAux p n.val (succUOf i n hlt).val :=
          descAux_nonneg p n.val (n.val - (succUOf i n hlt).val) (succUOf i n hlt).val (le_refl _)
        linarith
      by_cases hdesc : idxV nums i > idxV nums (nextU i n)
      · -- descent case
        have hbd : bodyPred nums n i.val = decide (idxV nums i > idxV nums (nextU i n)) :=
          bodyPred_eq_decide nums n i hlt hlen
        have hbdtrue : bodyPred nums n i.val = true := by rw [hbd]; exact decide_eq_true_eq.mpr hdesc
        -- value bound for cnt+1
        have hcnt1ub : ((cnt:ℤ)+1) + descAux p n.val (succUOf i n hlt).val ≤ n.val := by
          have hrec : descAux p n.val i.val
              = (if bodyPred nums n i.val then (1:ℤ) else 0) + descAux p n.val (i.val + 1) := by
            conv_lhs => unfold descAux
            rw [if_pos hlt]
          rw [hbdtrue] at hrec
          simp only [if_true] at hrec
          rw [hsuccval]
          have : descAux p n.val (i.val + 1) = descAux p n.val i.val - 1 := by linarith
          rw [this]; linarith [hcntub]
        have hbody : check_loop.body nums n cnt i
            = ok (cont (Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1)
                (by have hb : IScalarTy.I64.numBits = 64 := rfl; rw [hb]; constructor <;> linarith [hcnt0, hcntle, hn100, hbig1, hbig2]),
              succUOf i n hlt)) := by
          exact check_loop_body_pos_descent nums n cnt i hlt hlen (by omega)
            (by constructor <;> linarith [hcnt0, hcntle, hn100, hbig1, hbig2]) hdesc
        obtain ⟨v, hv1, hv2⟩ := hrec0 (Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1)
            (by have hb : IScalarTy.I64.numBits = 64 := rfl; rw [hb]; constructor <;> linarith [hcnt0, hcntle, hn100, hbig1, hbig2]))
            (by
              show (0:ℤ) ≤ ((Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1) _ : Std.I64) : ℤ)
              have : ((Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1)
                  (by have hb : IScalarTy.I64.numBits = 64 := rfl; rw [hb]; constructor <;> linarith [hcnt0, hcnt1ub]) : Std.I64) : ℤ) = (cnt:ℤ)+1 :=
                Aeneas.Std.IScalar.ofInt_val_eq _
              rw [this]; linarith)
            (by
              show ((Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1) _ : Std.I64) : ℤ) + descAux p n.val (succUOf i n hlt).val ≤ (n.val:ℤ)
              have : ((Aeneas.Std.IScalar.ofIntCore ((cnt:ℤ)+1)
                  (by have hb : IScalarTy.I64.numBits = 64 := rfl; rw [hb]; constructor <;> linarith [hcnt0, hcnt1ub]) : Std.I64) : ℤ) = (cnt:ℤ)+1 :=
                Aeneas.Std.IScalar.ofInt_val_eq _
              rw [this]; exact hcnt1ub)
        refine ⟨v, ?_, ?_⟩
        · rw [check_loop_step]
          dsimp only
          rw [hbody, bind_ok]
          exact hv1
        · -- value equality
          have hvval : ((v : ℤ)) = ((cnt:ℤ)+1) + descAux p n.val (succUOf i n hlt).val := by
            rw [hv2, Aeneas.Std.IScalar.ofInt_val_eq]
          have hrecI : descAux p n.val i.val
              = (1:ℤ) + descAux p n.val (i.val + 1) := by
            conv_lhs => unfold descAux; rw [if_pos hlt]
            rw [hp, hbdtrue]; simp only [if_true]
          rw [hvval, hsuccval]
          rw [hrecI]
          push_cast
          ring
      · -- non-descent case
        have hbd : bodyPred nums n i.val = decide (idxV nums i > idxV nums (nextU i n)) :=
          bodyPred_eq_decide nums n i hlt hlen
        have hbdfalse : bodyPred nums n i.val = false := by
          rw [hbd]; exact decide_eq_false_iff_not.mpr hdesc
        have hbody : check_loop.body nums n cnt i
            = ok (cont (cnt, succUOf i n hlt)) := by
          exact check_loop_body_pos_none nums n cnt i hlt hlen (by omega) hdesc
        obtain ⟨v, hv1, hv2⟩ := hrec0 cnt hcnt0 (by
          -- cnt + descAux p n (succUOf).val ≤ n.val
          have hrec : descAux p n.val i.val
              = (if bodyPred nums n i.val then (1:ℤ) else 0) + descAux p n.val (i.val + 1) := by
            conv_lhs => unfold descAux
            rw [if_pos hlt]
          rw [hbdfalse] at hrec
          rw [if_neg (by simp : ¬ (false = true))] at hrec
          rw [hsuccval]
          linarith [hcntub])
        refine ⟨v, ?_, ?_⟩
        · rw [check_loop_step]
          dsimp only
          rw [hbody, bind_ok]
          exact hv1
        · -- value equality: cnt + descAux p n (succUOf).val = cnt + descAux p n i.val
          have hrec : descAux p n.val i.val
              = (if bodyPred nums n i.val then (1:ℤ) else 0) + descAux p n.val (i.val + 1) := by
            conv_lhs => unfold descAux
            rw [if_pos hlt]
          rw [hbdfalse] at hrec
          rw [if_neg (by simp : ¬ (false = true))] at hrec
          have : descAux p n.val (succUOf i n hlt).val = descAux p n.val i.val := by
            rw [hsuccval]; linarith
          rw [hv2, this]
    · -- i.val = n.val : negative branch (same as base but succ fuel)
      have hinotlt : ¬ i < n := by
        intro h; have : i.val < n.val := h; omega
      have hbody : check_loop.body nums n cnt i = ok (done cnt) :=
        check_loop_body_neg nums n cnt i hinotlt
      refine ⟨cnt, ?_, ?_⟩
      · rw [check_loop_step]
        dsimp only
        rw [hbody, bind_ok]
      · have hzero : descAux p n.val i.val = 0 := by
          unfold descAux
          rw [if_neg (by omega : ¬ i.val < n.val)]
        rw [hzero]; simp

/-- Natural-number index below the word bound, as a Usize. -/
def uNat (i : ℕ) (h : i < 2 ^ System.Platform.numBits) : Std.Usize :=
  ⟨i, h⟩

@[simp] theorem uNat_val (i : ℕ) (h : i < 2 ^ System.Platform.numBits) :
    (uNat i h).val = i := rfl

/-- `bodyPred` at an in-range index, phrased on fetched element values. -/
theorem bodyPred_eq_cmp (nums : Slice Std.I64) (n : Std.Usize) (i : Std.Usize)
    (a b : Std.I64)
    (hi : i.val < n.val) (hlen : n.val ≤ nums.val.length) (hn1 : 1 ≤ n.val)
    (ha : nums.val[i.val]? = some a) (hb : nums.val[(i.val + 1) % n.val]? = some b) :
    bodyPred nums n i.val = decide (a > b) := by
  rw [bodyPred_eq_decide nums n i hi hlen]
  have hin : i.val < nums.val.length := lt_of_lt_of_le hi hlen
  have hi2 : idxV nums i = nums.val[i.val] := idxV_eq nums i hin
  have hmodlt : (i.val + 1) % n.val < nums.val.length :=
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlen
  have hnextval : (nextU i n).val = (i.val + 1) % n.val := by
    have hmaxeq : max n.val 1 = n.val := by omega
    rw [nextU_val, hmaxeq]
  have hi3 : idxV nums (nextU i n) = nums.val[(i.val + 1) % n.val] := by
    rw [idxV_eq nums (nextU i n) (by rw [hnextval]; exact hmodlt)]
    congr 1
  rw [hi2, hi3]
  have e1 : nums.val[i.val] = a := by
    have := ha; rw [List.getElem?_eq_getElem hin] at this; exact Option.some.inj this
  have e2 : nums.val[(i.val + 1) % n.val] = b := by
    have := hb; rw [List.getElem?_eq_getElem hmodlt] at this; exact Option.some.inj this
  rw [e1, e2]

/-- The whole `check` function, for a nonempty slice, computes the descent count
    coerced to I64, compared against 1. -/
theorem check_value (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn100 : nums.val.length ≤ 100) :
    ∃ b : Bool, check nums = ok b ∧
      (b = true ↔ ((descAux (bodyPred nums (Slice.len nums)) nums.val.length 0 : ℤ) ≤ 1)) := by
  set n : Std.Usize := Slice.len nums with hn
  have hnval : n.val = nums.val.length := rfl
  have hnne : n ≠ 0#usize := by
    intro h
    have : n.val = 0 := by rw [h]; rfl
    omega
  have hlen : n.val ≤ nums.val.length := le_of_eq hnval
  have hn1n : 1 ≤ n.val := by rw [hnval]; exact hn1
  have hzero_u : (0#usize : Std.Usize).val = 0 := rfl
  have hfuel : n.val - (0#usize : Std.Usize).val ≤ n.val := by rw [hzero_u]; omega
  have hhi : (0#usize : Std.Usize).val ≤ n.val := by rw [hzero_u]; omega
  have hc0 : (0:ℤ) ≤ ((0#i64 : Std.I64) : ℤ) := by simp
  have hcl : ((0#i64 : Std.I64) : ℤ) ≤ (n.val : ℤ) := by simp
  have hcast0 : ((0#i64 : Std.I64) : ℤ) = 0 := by rfl
  have hub : ((0#i64 : Std.I64) : ℤ) + descAux (bodyPred nums n) n.val (0#usize : Std.Usize).val ≤ (n.val : ℤ) := by
    rw [hzero_u, hcast0, zero_add]
    have heq : descAux (bodyPred nums n) n.val 0
        = ((List.range n.val).countP (bodyPred nums n) : ℤ) := by
      have := descAux_eq_countP (bodyPred nums n) n.val n.val 0 (by omega)
      rw [this]; simp
    have hle : ((List.range n.val).countP (bodyPred nums n) : ℤ) ≤ (n.val : ℤ) := by
      have hcl : (List.range n.val).countP (bodyPred nums n) ≤ (List.range n.val).length :=
        List.countP_le_length
      rw [List.length_range] at hcl
      exact_mod_cast hcl
    rw [heq]
    linarith
  obtain ⟨v, hv1, hv2⟩ := check_loop_value nums n (0#i64) (0#usize) n.val hlen
    hfuel hhi hc0 hcl hn100 hub
  refine ⟨decide ((v : ℤ) ≤ 1), ?_, ?_⟩
  · unfold check
    rw [if_neg hnne]
    rw [hv1, bind_ok]
    congr 1
  · rw [decide_eq_true_eq]
    have hv2' : (v : ℤ) = (0:ℤ) + descAux (bodyPred nums n) n.val 0 := by
      rw [hv2, hzero_u]; simp
    rw [hv2']
    simp only [zero_add]
    rw [hnval]

end Aegis.Check

end -- Aegis.Check.Code.Spec3

/-!
# Specifications of `Aegis.Check.check`

LeetCode problem `check-if-array-is-sorted-and-rotated`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Check

def elt (nums : Slice Std.I64) (i : ℕ) : ℤ :=
  match nums.val[i]? with
  | some x => x.val
  | none => 0

def eltMod (nums : Slice Std.I64) (i : ℤ) : ℤ :=
  elt nums ((i % (nums.val.length : ℤ)).toNat)

abbrev DescendingAt (nums : Slice Std.I64) (i : ℕ) : Prop :=
  elt nums i > elt nums ((i + 1) % nums.val.length)

def descentCount (nums : Slice Std.I64) : ℕ :=
  ((List.range nums.val.length).filter (fun i => DescendingAt nums i)).length

def CycSortedFrom (nums : Slice Std.I64) (s : ℕ) : Prop :=
  ∀ j, j < nums.val.length - 1 →
    elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail) and r = true if and only if there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n]. (This says nums is a rotation of a non-decreasing array.)
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s)) := by
  sorry

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r) := by
  sorry

/-- Let n = len(nums). The function returns true if and only if the number of indices i with 0 <= i < n such that nums[i] > nums[(i+1) mod n] is at most 1.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1) := by
  obtain ⟨b, hb_check, hb_iff⟩ := Aegis.Check.check_value nums hlen_lb hlen_ub
  -- Bridge: the descAux value equals the descent count.
  have hbridge : Aegis.Check.descAux (Aegis.Check.bodyPred nums (Slice.len nums)) nums.val.length 0
      = (descentCount nums : ℤ) := by
    have hdrop : ((List.range nums.val.length).drop 0)
        = List.range nums.val.length := by simp
    have hlen_eq : (Slice.len nums).val = nums.val.length := rfl
    have hcount : Aegis.Check.descAux (Aegis.Check.bodyPred nums (Slice.len nums)) nums.val.length 0
        = ((List.range nums.val.length).drop 0).countP (Aegis.Check.bodyPred nums (Slice.len nums)) := by
      have key := Aegis.Check.descAux_eq_countP (Aegis.Check.bodyPred nums (Slice.len nums))
        (Slice.len nums) nums.val.length 0 (by rw [hlen_eq]; omega)
      rw [hlen_eq] at key
      rw [key, hdrop]
    rw [hcount]
    -- descentCount = filter length = countP of decide DescendingAt
    have hfilter : descentCount nums
        = (List.range nums.val.length).countP (fun i => decide (DescendingAt nums i)) := by
      unfold descentCount
      rw [List.countP_eq_length_filter]
    rw [hfilter]
    -- bodyPred at i = decide (DescendingAt nums i) for i < len
    have hpred : ∀ x ∈ List.range nums.val.length,
        (Aegis.Check.bodyPred nums (Slice.len nums) x = true)
          ↔ (decide (DescendingAt nums x) = true) := by
      intro x hx
      rw [List.mem_range] at hx
      have hn1 : 1 ≤ (Slice.len nums).val := by
        show 1 ≤ nums.val.length; exact hlen_lb
      have hbound : x < 2 ^ System.Platform.numBits := by
        have := Aegis.Check.uscalar_val_lt (Slice.len nums)
        omega
      set ui : Std.Usize := Aegis.Check.uNat x hbound with hui
      have hui_val : ui.val = x := rfl
      have hilt : ui.val < (Slice.len nums).val := by
        show x < nums.val.length; exact hx
      have ha : nums.val[ui.val]? = some (nums.val[ui.val]) :=
        List.getElem?_eq_getElem hilt
      have hmodlt : (ui.val + 1) % (Slice.len nums).val < nums.val.length := by
        rw [hui_val]
        exact Nat.mod_lt _ (by omega)
      have hb : nums.val[(ui.val + 1) % (Slice.len nums).val]?
          = some (nums.val[(ui.val + 1) % (Slice.len nums).val]) :=
        List.getElem?_eq_getElem hmodlt
      have hmodlt2 : (ui.val + 1) % nums.val.length < nums.val.length := by
        exact Nat.mod_lt _ (by omega)
      have hb2 : nums.val[(ui.val + 1) % nums.val.length]?
          = some (nums.val[(ui.val + 1) % nums.val.length]) :=
        List.getElem?_eq_getElem hmodlt2
      have hcmp := Aegis.Check.bodyPred_eq_cmp nums (Slice.len nums) ui (nums.val[ui.val])
        (nums.val[(ui.val + 1) % (Slice.len nums).val]) hilt (le_of_eq rfl) hn1 ha hb
      rw [← hui_val]
      rw [hcmp]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      show (nums.val[ui.val] > nums.val[(ui.val + 1) % (Slice.len nums).val])
        ↔ DescendingAt nums ui.val
      unfold DescendingAt elt
      simp only [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hmodlt2]
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    rw [hdrop, List.countP_congr hpred]
  refine ⟨b, hb_check, ?_⟩
  rw [hb_iff, hbridge]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1)) := by
  sorry

/-- Let n = len(nums). For every integer k, let nums' be the slice of length n defined by nums'[i] = nums[(i+k) mod n] for 0 <= i < n. Then the function returns the same boolean result on nums' as it does on nums (i.e., check(nums') = check(nums)).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that: (1) nums[s] <= nums[i] for every i with 0 <= i < n (i.e., nums[s] is a minimum element), and (2) for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, there exist two distinct indices i and j with 0 <= i < n, 0 <= j < n, i != j, such that nums[i] > nums[(i+1) mod n] and nums[j] > nums[(j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, for every integer s with 0 <= s < n there exists an index j with 0 <= j < n-1 such that nums[(s+j) mod n] > nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length)) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true and not all elements of nums are equal (i.e., there exist i and j with 0 <= i < n, 0 <= j < n such that nums[i] != nums[j]), there is exactly one index i with 0 <= i < n such that nums[i] > nums[(i+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i) := by
  sorry

/-- Let n = len(nums). If there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n], then the function returns true.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true) := by
  sorry

end AegisSpec.Check
