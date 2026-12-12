import Aegis.Flipgame.Code.Funs

/-
Proof of `spec_2` (card-flipping-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Flipgame.Code.Termination

/-!
# Termination of `flipgame`

The generated `flipgame` code uses `ControlFlow`-based loops built on
`Aeneas.Std.loop`.  Although the functions return a `Result`, every step that
performs an array access does so only when the index is known to be in bounds,
and the loop increment does not overflow, so no step can actually error.
Consequently `flipgame` always returns `ok r` for some `r`, which is what
`spec_2` requires.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.Flipgame

/-- The value of the `I64` literal `1` is `1`. -/
theorem i64_one_val : (1#i64).val = 1 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1
    (of_decide_eq_true (id (Eq.refl true))))

/-- The value of the `I64` literal `0` is `0`. -/
theorem i64_zero_val : (0#i64).val = 0 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0
    (of_decide_eq_true (id (Eq.refl true))))

/-- Any `I64` value is at least `-2^63`. -/
theorem i64_ge (v : Std.I64) : -2 ^ 63 ≤ v.val := by
  have := BitVec.le_toInt v.bv
  simpa using this

/-- Any `I64` value is below `2^63`. -/
theorem i64_lt (v : Std.I64) : v.val < 2 ^ 63 := by
  have := BitVec.toInt_lt (x := v.bv)
  simpa using this

/-- When the bounds check passes, `tryMk` returns `ok`. -/
theorem IScalar.tryMk_ok {ty : IScalarTy} (x : ℤ)
    (h : -2 ^ (ty.numBits - 1) ≤ x ∧ x < 2 ^ (ty.numBits - 1)) :
    IScalar.tryMk ty x = ok (IScalar.ofIntCore x h) := by
  have hcb : IScalar.check_bounds ty x = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]; exact h
  unfold IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hcb]
  rfl

/-- Adding one to an `I64` value that stays below `2^63` does not error and
produces a value whose `.val` is `v.val + 1`. -/
theorem i64_add_one_ok (v : Std.I64) (hlt : v.val + 1 < 2 ^ 63) :
    ∃ w : Std.I64, v + 1#i64 = ok w ∧ w.val = v.val + 1 := by
  have hb : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ v.val + 1 ∧
      v.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    rw [h64]
    refine ⟨?_, by simpa using hlt⟩
    have := i64_ge v
    norm_num
    omega
  refine ⟨IScalar.ofIntCore (v.val + 1) hb, ?_, ?_⟩
  · -- compute the addition through the `tryMk` machinery
    show IScalar.add v (1#i64) = ok (IScalar.ofIntCore (v.val + 1) hb)
    unfold IScalar.add
    have hval : (↑v + ↑(1#i64) : ℤ) = v.val + 1 := by rw [i64_one_val]
    rw [hval]
    exact IScalar.tryMk_ok _ hb
  · show (IScalar.ofIntCore (v.val + 1) hb).val = v.val + 1
    exact IScalar.ofInt_val_eq hb

/-- The in-bounds body of the inner loop reduces to `ok (cont ...)` with the
updated `appears`/`forbidden` flags and incremented index. -/
theorem flipgame_loop0_loop0_body_eq (fronts backs : Slice Std.I64) (n : Std.Usize)
    (x : Std.I64) (appears forbidden : Bool) (i : Std.Usize) (i1 i2 : Std.I64)
    (hi_lt : (i.val : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hin : i < n) (hi1 : fronts.index_usize i = ok i1)
    (hi2 : backs.index_usize i = ok i2)
    (hadd : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hi_lt)) :
    flipgame_loop0_loop0.body fronts backs n x appears forbidden i
      = ok (ControlFlow.cont
          (if i1 = x then true else if i2 = x then true else appears,
            if i1 = x then (if i2 = x then true else forbidden) else forbidden,
            UScalar.ofNatCore (i.val + 1) hi_lt)) := by
  unfold flipgame_loop0_loop0.body
  simp only [hin, ite_true, hi1, hi2, hadd, Aeneas.Std.bind_ok]
  split_ifs with h1 h2 h2 <;> simp only [Aeneas.Std.bind_ok]

/-- The abstract length of a slice equals the length of its underlying list. -/
theorem leng_eq_length (v : Slice Std.I64) :
    (v.leng : Nat) = (↑v : List Std.I64).length := by
  unfold Aeneas.Std.Slice.leng Aeneas.Std.Slice.val
  exact (Data.ListN.ListN_length v.list).symm

/-- In-bounds array indexing does not error. -/
theorem index_usize_eq_ok (v : Slice Std.I64) (i : Usize)
    (h : i.val < (↑v : List Std.I64).length) :
    ∃ w, v.index_usize i = ok w := by
  unfold Aeneas.Std.Slice.index_usize
  have hsome : v[i]? = some ((↑v : List Std.I64)[i.val]'h) := by
    rw [Slice.getElem?_Usize_eq]; exact List.getElem?_eq_getElem h
  rw [hsome]
  exact ⟨_, rfl⟩

/-- `tryMkOpt` returns `some` when the value is in bounds. -/
theorem tryMkOpt_some (ty : UScalarTy) (x : ℕ) (h : x < 2 ^ ty.numBits) :
    UScalar.tryMkOpt ty x = some (UScalar.ofNatCore x h) := by
  unfold Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by rw [Aeneas.Std.UScalar.check_bounds]; exact decide_eq_true_eq.mpr h)]

/-- Adding two `Usize` values does not error when the sum is small enough. -/
theorem add_ok (x y : Std.Usize)
    (h : (x.val + y.val : ℕ) < 2 ^ UScalarTy.Usize.numBits) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  show Aeneas.Std.UScalar.add x y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk
  rw [tryMkOpt_some _ _ h]
  rfl

/-- The inner loop `flipgame_loop0_loop0` always terminates with an `ok`.
We require `n.val ≤ 1000` so that the loop increment `i + 1` cannot overflow. -/
theorem flipgame_loop0_loop0_ok (fronts backs : Slice Std.I64)
    (n : Usize) (x : Std.I64)
    (hl : fronts.leng = backs.leng) (hn : n = fronts.leng) (hnle : n.val ≤ 1000) :
    ∀ (k : Nat) (appears forbidden : Bool) (i : Usize),
      n.val - i.val ≤ k →
      ∃ a f, flipgame_loop0_loop0 fronts backs n x appears forbidden i
        = ok (a, f) := by
  intro k
  induction k with
  | zero =>
    intro appears forbidden i hk
    -- n.val - i.val ≤ 0 means i.val ≥ n.val, so i ≥ n: loop terminates at once.
    have hin : ¬ (i < n) := by
      rw [UScalar.lt_equiv]; omega
    refine ⟨appears, forbidden, ?_⟩
    rw [flipgame_loop0_loop0.eq_1, Aeneas.Std.loop.eq_1]
    unfold flipgame_loop0_loop0.body
    simp only [hin, ite_false]
    exact bind_tc_ok _ _
  | succ k IH =>
    intro appears forbidden i hk
    by_cases hin : i < n
    · -- in bounds: body does two array accesses then continues with i+1
      have hfront : i.val < (↑fronts : List Std.I64).length := by
        rw [← leng_eq_length, ← hn]; exact hin
      have hback : i.val < (↑backs : List Std.I64).length := by
        rw [← leng_eq_length, ← hl, ← hn]; exact hin
      obtain ⟨i1, hi1⟩ := index_usize_eq_ok fronts i hfront
      obtain ⟨i2, hi2⟩ := index_usize_eq_ok backs i hback
      -- the increment does not overflow since i < n ≤ 1000 < 2^32 ≤ 2^numBits
      have hi_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits
        have : i.val < 1000 := by rw [UScalar.lt_equiv] at hin; omega
        calc i.val + 1 ≤ 1000 := by omega
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
      -- the increment `i + 1#usize` evaluates to `ok` with value `i.val + 1`
      have hadd : i + 1#usize = ok (UScalar.ofNatCore (i.val + 1) hi_lt) := by
        have := add_ok i (1#usize) (by
          show i.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits
          have : (1#usize).val = 1 := UScalar.ofNatCore_val_eq _
          omega)
        exact this
      have hval : (UScalar.ofNatCore (i.val + 1) hi_lt : Std.Usize).val = i.val + 1 :=
        UScalar.ofNatCore_val_eq _
      -- reduce the body to a single `ok (cont ...)`
      have hbody := flipgame_loop0_loop0_body_eq fronts backs n x appears forbidden
        i i1 i2 hi_lt hin hi1 hi2 hadd
      -- the flags after this iteration
      set na : Bool := if i1 = x then true else if i2 = x then true else appears with hna
      set nf : Bool := if i1 = x then (if i2 = x then true else forbidden) else forbidden with hnf
      -- apply the induction hypothesis to the incremented index and new flags
      have hjlt : n.val - (UScalar.ofNatCore (i.val + 1) hi_lt : Std.Usize).val ≤ k := by
        rw [hval]
        have : i.val < n.val := by rw [UScalar.lt_equiv] at hin; exact hin
        omega
      obtain ⟨a, f, hIH⟩ := IH na nf (UScalar.ofNatCore (i.val + 1) hi_lt) hjlt
      refine ⟨a, f, ?_⟩
      rw [flipgame_loop0_loop0.eq_1, Aeneas.Std.loop.eq_1]
      dsimp only
      rw [hbody, Aeneas.Std.bind_ok]
      exact hIH
    · -- out of bounds: terminates immediately
      have hk' : n.val - i.val ≤ k := by
        have : n.val ≤ i.val := by rw [UScalar.lt_equiv] at hin; omega
        omega
      exact IH appears forbidden i hk'

/-- The outer loop `flipgame_loop0` always terminates with an `ok`. -/
theorem flipgame_loop0_ok (fronts backs : Slice Std.I64)
    (n : Usize)
    (hl : fronts.leng = backs.leng) (hn : n = fronts.leng) (hnle : n.val ≤ 1000) :
    ∃ r : Std.I64, flipgame_loop0 fronts backs n 1#i64 = ok r := by
  -- induction on the measure 2001 - x.val
  have key : ∀ (m : Nat) (y : Std.I64), (2001 - y.val ≤ m) →
      ∃ r : Std.I64, flipgame_loop0 fronts backs n y = ok r := by
    intro m
    induction m with
    | zero =>
      intro y hy
      -- 2001 - y.val ≤ 0 means y.val ≥ 2001, so y > 2000 → done 0
      have hgt : (2000#i64) < y := by
        rw [IScalar.lt_equiv]
        have h2000 : (2000#i64).val = 2000 := by simp
        omega
      refine ⟨0#i64, ?_⟩
      rw [flipgame_loop0.eq_1, Aeneas.Std.loop.eq_1]
      have hbody : flipgame_loop0.body fronts backs n y
          = ok (ControlFlow.done (0#i64)) := by
        unfold flipgame_loop0.body
        rw [if_neg (not_le.mpr hgt)]
      rw [hbody, Aeneas.Std.bind_ok]
    | succ m IH =>
      intro y hy
      by_cases hle : y ≤ 2000#i64
      · -- run inner loop then branch
        obtain ⟨appears, forbidden, hinner⟩ :=
          flipgame_loop0_loop0_ok fronts backs n y hl hn hnle (n.val) false false 0#usize
            (by simp)
        have hy2000 : y.val ≤ 2000 := by
          have := (IScalar.le_equiv y (2000#i64)).mp hle
          simpa using this
        -- the increment `y + 1#i64` evaluates to a value `w` with `w.val = y.val + 1`
        obtain ⟨w, hweq, hwval⟩ := i64_add_one_ok y (by have := i64_lt y; omega)
        -- reduce the body: inner call, then the `if`s, then the add bind
        rw [flipgame_loop0.eq_1, Aeneas.Std.loop.eq_1]
        have hbody : flipgame_loop0.body fronts backs n y
            = ok (if appears then (if forbidden
                then ControlFlow.cont w
                else ControlFlow.done y)
              else ControlFlow.cont w) := by
          have hbody2 : (do let x1 ← y + 1#i64; ok (ControlFlow.cont x1) :
              Result (ControlFlow Std.I64 Std.I64))
              = ok (ControlFlow.cont w) := by
            rw [hweq, Aeneas.Std.bind_ok]
          unfold flipgame_loop0.body
          rw [if_pos hle, hinner, Aeneas.Std.bind_ok]
          split_ifs with h1 h2 h1
          · subst h1; subst h2; exact hbody2
          · subst h1
            show (if (true : Bool) = true then
                if forbidden = true then (do let x1 ← y + 1#i64; ok (ControlFlow.cont x1))
                  else ok (ControlFlow.done y)
                else (do let x1 ← y + 1#i64; ok (ControlFlow.cont w)))
                = ok (ControlFlow.done y)
            rw [if_pos rfl, if_neg h2]
          · have hfalse : appears = false := by
              rcases Bool.eq_false_or_eq_true appears with h | h
              · exact absurd h h1
              · exact h
            subst hfalse
            show (do let x1 ← y + 1#i64; ok (ControlFlow.cont x1)) = ok (ControlFlow.cont w)
            exact hbody2
        rw [hbody, Aeneas.Std.bind_ok]
        -- now branch on appears / forbidden
        split_ifs with h1 h2
        · -- appears, forbidden → cont w: recurse
          have hmeasure : (2001 - w.val : ℤ) ≤ m := by
            rw [hwval]
            omega
          exact IH w hmeasure
        · -- appears, ¬forbidden → done y, finished
          exact ⟨y, rfl⟩
        · -- ¬appears → cont w: recurse
          have hmeasure : (2001 - w.val : ℤ) ≤ m := by
            rw [hwval]
            omega
          exact IH w hmeasure
      · -- y > 2000 → done 0
        have hgt : (2000#i64) < y := by rw [not_le] at hle; exact hle
        refine ⟨0#i64, ?_⟩
        rw [flipgame_loop0.eq_1, Aeneas.Std.loop.eq_1]
        have hbody : flipgame_loop0.body fronts backs n y
            = ok (ControlFlow.done (0#i64)) := by
          unfold flipgame_loop0.body
          rw [if_neg (not_le.mpr hgt)]
        rw [hbody, Aeneas.Std.bind_ok]
  have h1 : (1#i64).val = 1 := i64_one_val
  refine key (2000) (1#i64) ?_
  rw [h1]
  norm_num

/-- The top-level `flipgame` always terminates with an `ok`. -/
theorem flipgame_ok (fronts backs : Slice Std.I64)
    (hl : fronts.val.length = backs.val.length)
    (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000) :
    ∃ r : Std.I64, flipgame fronts backs = ok r := by
  show ∃ r : Std.I64, flipgame_loop0 fronts backs (Slice.len fronts) 1#i64 = ok r
  have hlen : (Slice.len fronts).val = fronts.val.length := by
    simp [Slice.len]
  -- `leng` equals the underlying list length
  have hlengval : ∀ v : Slice Std.I64, v.leng = (↑v : List Std.I64).length :=
    fun v => leng_eq_length v
  have hnle : (Slice.len fronts).val ≤ 1000 := by rw [hlen]; exact hn2
  have hleng_eq : fronts.leng = backs.leng := by
    rw [hlengval fronts, hlengval backs]; exact hl
  refine flipgame_loop0_ok fronts backs (Slice.len fronts) hleng_eq ?_ hnle
  show (Slice.len fronts) = fronts.leng
  exact Eq.symm ((fun {a b} => Nat.succ_inj.mp) (congrArg Nat.succ (hlengval fronts)))

end Aegis.Flipgame

end -- Aegis.Flipgame.Code.Termination

/-!
# Specifications of `Aegis.Flipgame.flipgame`

LeetCode problem `card-flipping-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.Flipgame

  def vals (s : Slice Std.I64) : List Int := s.val.map fun v => v.val

  def Appears (fronts backs : Slice Std.I64) (x : Int) : Prop :=
    ∃ i : Nat, (vals fronts)[i]? = some x ∨ (vals backs)[i]? = some x

  def Locked (fronts backs : Slice Std.I64) (x : Int) : Prop :=
    ∃ i : Nat, (vals fronts)[i]? = some x ∧ (vals backs)[i]? = some x

  def candidates (fronts backs : Slice Std.I64) : Set Int :=
    {x | Appears fronts backs x ∧ ¬ Locked fronts backs x}

  def IsIndexSet (n : Nat) (S : Finset Nat) : Prop := S ⊆ Finset.range n

  def upVal (fronts backs : Slice Std.I64) (S : Finset Nat) (i : Nat) : Option Int :=
    match (vals fronts)[i]?, (vals backs)[i]? with
    | some f, some b => some (if i ∈ S then b else f)
    | _, _ => none

  def downVal (fronts backs : Slice Std.I64) (S : Finset Nat) (i : Nat) : Option Int :=
    match (vals fronts)[i]?, (vals backs)[i]? with
    | some f, some b => some (if i ∈ S then f else b)
    | _, _ => none

  def Good (fronts backs : Slice Std.I64) (S : Finset Nat) (x : Int) : Prop :=
    (∃ i : Nat, downVal fronts backs S i = some x) ∧
      ∀ i : Nat, upVal fronts backs S i ≠ some x

  def swapCard (fronts backs : List Std.I64) (i : Nat) : List Std.I64 × List Std.I64 :=
    match fronts[i]?, backs[i]? with
    | some f, some b => (fronts.set i b, backs.set i f)
    | _, _ => (fronts, backs)

  def reindex (l : List Std.I64) (p : Nat → Nat) : List Std.I64 :=
    (List.range l.length).filterMap fun i => l[p i]?

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, the following holds. Define a value x to appear if there is some i with 0 <= i < n and (fronts[i] = x or backs[i] = x), and define x to be locked if there is some i with 0 <= i < n and fronts[i] = x and backs[i] = x. Let A be the set of all integers x that appear and are not locked. If A is nonempty, then r is the least integer in A: r is in A and r <= x for every x in A. If A is empty, then r = 0.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_1 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        (((candidates fronts backs).Nonempty →
            r.val ∈ candidates fronts backs ∧
              ∀ x ∈ candidates fronts backs, r.val ≤ x) ∧
          (candidates fronts backs = ∅ → r.val = 0)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          (((candidates fronts backs).Nonempty →
              r.val ∈ candidates fronts backs ∧
                ∀ x ∈ candidates fronts backs, r.val ≤ x) ∧
            (candidates fronts backs = ∅ → r.val = 0))) := by
    sorry

  /-- For every input satisfying the preconditions, flipgame(fronts, backs) returns a result r (it does not fail).
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_2 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∃ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r := by
    exact Aegis.Flipgame.flipgame_ok fronts backs hl hn1 hn2

  theorem spec_2_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∃ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, we have 0 <= r <= 2000.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_3 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        0 ≤ r.val ∧ r.val ≤ 2000 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          0 ≤ r.val ∧ r.val ≤ 2000) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, there exists an index i with 0 <= i < n such that fronts[i] = r or backs[i] = r.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_4 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        Appears fronts backs r.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          Appears fronts backs r.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, for every i with 0 <= i < n, it is not the case that both fronts[i] = r and backs[i] = r.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_5 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∀ (i : Nat) (hi : i < fronts.val.length) (hi' : i < backs.val.length),
          ¬ ((fronts.val[i]'hi).val = r.val ∧ (backs.val[i]'hi').val = r.val) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∀ (i : Nat) (hi : i < fronts.val.length) (hi' : i < backs.val.length),
            ¬ ((fronts.val[i]'hi).val = r.val ∧ (backs.val[i]'hi').val = r.val)) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, there exists a set S of indices with S subset of {0,...,n-1} such that: (i) for some i in {0,...,n-1}, the down-facing value of card i under S is r, meaning fronts[i] = r if i is in S and backs[i] = r if i is not in S; and (ii) for every j in {0,...,n-1}, the up-facing value of card j under S is not r, meaning backs[j] != r if j is in S and fronts[j] != r if j is not in S.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_6 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∃ S : Finset Nat, IsIndexSet fronts.val.length S ∧ Good fronts backs S r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∃ S : Finset Nat, IsIndexSet fronts.val.length S ∧ Good fronts backs S r.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r with r != 0, for every integer x with 1 <= x < r and every set S of indices with S subset of {0,...,n-1}, x is not good under S. That is, it is not the case that both (a) some card has x facing down under S and (b) no card has x facing up under S, where under S the up value of card i is backs[i] if i is in S and fronts[i] otherwise, and the down value is the other side.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_7 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
        ∀ x : Int, 1 ≤ x → x < r.val → ∀ S : Finset Nat, IsIndexSet fronts.val.length S →
          ¬ Good fronts backs S x := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r → r.val ≠ 0 →
          ∀ x : Int, 1 ≤ x → x < r.val → ∀ S : Finset Nat, IsIndexSet fronts.val.length S →
            ¬ Good fronts backs S x) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, r = 0 if and only if there is no integer x and no set S of indices with S subset of {0,...,n-1} such that x is good under S, where under S the up value of card i is backs[i] if i is in S and fronts[i] otherwise, and x is good under S if x is the down value of some card and is not the up value of any card.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_8 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        (r.val = 0 ↔ ¬ ∃ x : Int, ∃ S : Finset Nat,
          IsIndexSet fronts.val.length S ∧ Good fronts backs S x) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          (r.val = 0 ↔ ¬ ∃ x : Int, ∃ S : Finset Nat,
            IsIndexSet fronts.val.length S ∧ Good fronts backs S x)) := by
    sorry

  /-- For every input satisfying the preconditions and every index i with 0 <= i < n, let fronts' and backs' be the arrays obtained from fronts and backs by swapping the two entries of card i: fronts'[i] = backs[i], backs'[i] = fronts[i], and for every j with 0 <= j < n and j != i, fronts'[j] = fronts[j] and backs'[j] = backs[j]. Whenever flipgame(fronts, backs) returns a result r and flipgame(fronts', backs') returns a result r', we have r = r'.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_9 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ (i : Nat) (_hi : i < fronts.val.length) (fronts' backs' : Slice Std.I64),
        fronts'.val = (swapCard fronts.val backs.val i).1 →
        backs'.val = (swapCard fronts.val backs.val i).2 →
        ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ (i : Nat) (_hi : i < fronts.val.length) (fronts' backs' : Slice Std.I64),
          fronts'.val = (swapCard fronts.val backs.val i).1 →
          backs'.val = (swapCard fronts.val backs.val i).2 →
          ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
            Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val) := by
    sorry

  /-- For every input satisfying the preconditions and every permutation p of the index set {0,...,n-1}, define fronts' and backs' by fronts'[i] = fronts[p(i)] and backs'[i] = backs[p(i)] for every i with 0 <= i < n. Whenever flipgame(fronts, backs) returns a result r and flipgame(fronts', backs') returns a result r', we have r = r'.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_10 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ (p : Nat → Nat),
        (∀ i, i < fronts.val.length → p i < fronts.val.length) →
        (∀ j, j < fronts.val.length → ∃ i, i < fronts.val.length ∧ p i = j) →
        ∀ (fronts' backs' : Slice Std.I64),
          fronts'.val = reindex fronts.val p →
          backs'.val = reindex backs.val p →
          ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
            Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ (p : Nat → Nat),
          (∀ i, i < fronts.val.length → p i < fronts.val.length) →
          (∀ j, j < fronts.val.length → ∃ i, i < fronts.val.length ∧ p i = j) →
          ∀ (fronts' backs' : Slice Std.I64),
            fronts'.val = reindex fronts.val p →
            backs'.val = reindex backs.val p →
            ∀ r r' : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
              Aegis.Flipgame.flipgame fronts' backs' = ok r' → r.val = r'.val) := by
    sorry

  /-- For every input satisfying the preconditions, whenever flipgame(fronts, backs) returns a result r, for every integer x with 1 <= x <= 2000, if x appears in fronts or backs and is not locked, then r != 0 and r <= x. Here x appears if there is i with 0 <= i < n and (fronts[i] = x or backs[i] = x), and x is locked if there is i with 0 <= i < n and fronts[i] = x and backs[i] = x.
    Preconditions: Let n = len(fronts). The inputs satisfy len(fronts) = len(backs), 1 <= n <= 1000, and for every i with 0 <= i < n, 1 <= fronts[i] <= 2000 and 1 <= backs[i] <= 2000. -/
  theorem spec_11 (fronts backs : Slice Std.I64)
      (hl : fronts.val.length = backs.val.length)
      (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
      (hf : ∀ i (hi : i < fronts.val.length),
        1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
      (hb : ∀ i (hi : i < backs.val.length),
        1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000) :
      ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
        ∀ x : Int, 1 ≤ x → x ≤ 2000 → Appears fronts backs x →
          ¬ Locked fronts backs x → r.val ≠ 0 ∧ r.val ≤ x := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (fronts backs : Slice Std.I64)
        (hl : fronts.val.length = backs.val.length)
        (hn1 : 1 ≤ fronts.val.length) (hn2 : fronts.val.length ≤ 1000)
        (hf : ∀ i (hi : i < fronts.val.length),
          1 ≤ (fronts.val[i]'hi).val ∧ (fronts.val[i]'hi).val ≤ 2000)
        (hb : ∀ i (hi : i < backs.val.length),
          1 ≤ (backs.val[i]'hi).val ∧ (backs.val[i]'hi).val ≤ 2000), ∀ r : Std.I64, Aegis.Flipgame.flipgame fronts backs = ok r →
          ∀ x : Int, 1 ≤ x → x ≤ 2000 → Appears fronts backs x →
            ¬ Locked fronts backs x → r.val ≠ 0 ∧ r.val ≤ x) := by
    sorry

  end AegisSpec.Flipgame
