import Aegis.IsDecomposable.Code.Funs

/-
Proof of `spec_7` (check-if-string-is-decomposable-into-value-equal-substrings).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsDecomposable.InnerLoop

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.IsDecomposable

namespace Aegis.IsDecomposable

theorem add_one_ok (j : Std.Usize) (hb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    j + 1#usize = ok (⟨j.val + 1, hb⟩ : Std.Usize) := by
  show UScalar.tryMk UScalarTy.Usize (↑j + ↑(1#usize)) = _
  have h1 : (↑(1#usize) : ℕ) = 1 := rfl
  rw [h1]
  unfold Aeneas.Std.UScalar.tryMk
  simp only [UScalar.tryMkOpt]
  have hcb : UScalar.check_bounds UScalarTy.Usize (↑j + 1) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_eq]; exact hb
  rw [dif_pos hcb]
  rfl

/-- In range, `index_usize` returns `ok` of the byte. -/
theorem index_eq_ok (s : Slice Std.U8) (k : Std.Usize) (hk : k.val < s.val.length) :
    Slice.index_usize s k = ok (s.val[k.val]'hk) := by
  unfold Slice.index_usize
  rw [show s[k]? = some (s.val[k.val]'hk) from List.getElem?_eq_getElem hk]

/-- All-equal case: when `j < n`, the inner loop body returns `cont (j+1)`. -/
theorem body_step (s : Slice Std.U8) (n i j : Std.Usize) (hjn : j.val < n.val)
    (hlen : n.val ≤ s.val.length) (hi : i.val < s.val.length)
    (hb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (heq : ∀ (a b : ℕ) (ha : a < s.val.length) (hb : b < s.val.length),
      s.val[a]'ha = s.val[b]'hb) :
    is_decomposable_loop0_loop0.body s n i j
      = ok (cont (⟨j.val + 1, hb⟩ : Std.Usize)) := by
  have hjlen : j.val < s.val.length := lt_of_lt_of_le hjn hlen
  have hilen : i.val < s.val.length := hi
  have hjbyte : s.val[j.val]'hjlen = s.val[i.val]'hilen := heq _ _ hjlen hilen
  have hjidx : Slice.index_usize s j = ok (s.val[j.val]'hjlen) := index_eq_ok s j hjlen
  have hiidx : Slice.index_usize s i = ok (s.val[i.val]'hilen) := index_eq_ok s i hilen
  have hjn' : j < n := hjn
  unfold is_decomposable_loop0_loop0.body
  rw [if_pos hjn', hjidx, hiidx]
  show ((ok (s.val[j.val]'hjlen) : Result Std.U8) >>= fun i1 =>
        (ok (s.val[i.val]'hilen) : Result Std.U8) >>= fun i2 =>
          if i1 = i2 then (do let j1 ← j + 1#usize; ok (cont j1)) else ok (done j))
      = ok (cont (⟨j.val + 1, hb⟩ : Std.Usize))
  rw [bind_tc_ok, bind_tc_ok]
  rw [hjbyte]
  rw [if_pos rfl]
  rw [add_one_ok j hb]
  show (ok (⟨j.val + 1, hb⟩ : Std.Usize) >>= fun j1 => ok (cont j1))
      = ok (cont (⟨j.val + 1, hb⟩ : Std.Usize))
  rw [bind_tc_ok]

/-- One unfolding step of the inner loop when `j < n`: it computes the body (which
    returns `cont (j+1)` in the all-equal case) and continues the loop at `j+1`. -/
theorem inner_step (s : Slice Std.U8) (n i j : Std.Usize)
    (hlen : n.val ≤ s.val.length) (hi : i.val < s.val.length)
    (hjn : j.val < n.val)
    (hb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (heq : ∀ (a b : ℕ) (ha : a < s.val.length) (hb : b < s.val.length),
      s.val[a]'ha = s.val[b]'hb) :
    is_decomposable_loop0_loop0 s n i j
      = is_decomposable_loop0_loop0 s n i (⟨j.val + 1, hb⟩ : Std.Usize) := by
  have hjlen : j.val < s.val.length := lt_of_lt_of_le hjn hlen
  unfold is_decomposable_loop0_loop0
  rw [Aeneas.Std.loop]
  rw [show is_decomposable_loop0_loop0.body s n i j
        = ok (cont (⟨j.val + 1, hb⟩ : Std.Usize)) from
      body_step s n i j hjn hlen hi hb heq]
  exact bind_tc_ok _ _

/-- The one-step fixpoint reduction when the body returns `done j`: the loop
    yields `ok j`. -/
theorem inner_loop_done (s : Slice Std.U8) (n i j : Std.Usize) :
    ((ok (done j) : Result (ControlFlow Std.Usize Std.Usize)) >>= fun r =>
        match r with
          | cont x => (loop (fun j1 => is_decomposable_loop0_loop0.body s n i j1) x
              : Result Std.Usize)
          | done x => (ok x : Result Std.Usize))
      = ok j := bind_tc_ok _ _

/-- The inner loop, started from any `j` with `j.val ≤ n.val`, terminates at `n`. -/
theorem inner_loop_eq (s : Slice Std.U8) (n i j : Std.Usize)
    (hlen : n.val ≤ s.val.length) (hi : i.val < s.val.length)
    (heq : ∀ (a b : ℕ) (ha : a < s.val.length) (hb : b < s.val.length),
      s.val[a]'ha = s.val[b]'hb) :
    ∀ (k : ℕ) (j : Std.Usize), j.val + k = n.val →
      is_decomposable_loop0_loop0 s n i j = ok n := by
  intro k
  induction k with
  | zero =>
    intro j hk
    have hjval : j.val = n.val := by omega
    have hjn : ¬ j.val < n.val := by omega
    unfold is_decomposable_loop0_loop0
    rw [Aeneas.Std.loop]
    have hbody : is_decomposable_loop0_loop0.body s n i j = ok (done j) := by
      unfold is_decomposable_loop0_loop0.body
      rw [if_neg (by exact hjn)]
    rw [hbody]
    refine Eq.trans (Std.pure_bind (done j) _) ?_
    exact congrArg ok (UScalar.val_eq_imp_iff.mpr hjval)
  | succ m ih =>
    intro j hk
    have hjn : j.val < n.val := by omega
    have hle : j.val + 1 ≤ n.val := Nat.succ_le_of_lt hjn
    have hb : j.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
      lt_of_le_of_lt hle (UScalar.hmax n)
    rw [inner_step s n i j hlen hi hjn hb heq]
    apply ih
    show j.val + 1 + m = n.val
    omega

/-- The subtraction of two sizes, when `i ≤ n`, returns `ok` of the truncated
    natural difference. -/
theorem sub_ok (n i : Std.Usize) (hin : i.val ≤ n.val) :
    UScalar.sub n i
      = ok (⟨n.val - i.val, by
          have := UScalar.hmax n; omega⟩ : Std.Usize) := by
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by omega)]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show (BitVec.ofNat UScalarTy.Usize.numBits (n.val - i.val)).toNat = n.val - i.val
  rw [BitVec.toNat_ofNat]
  have := UScalar.hmax n; have := UScalar.hmax i
  apply Nat.mod_eq_of_lt
  omega

/-- The modulo of two sizes, when `b ≠ 0`, returns `ok` of the truncated
    natural remainder. -/
theorem mod_ok (a b : Std.Usize) (hb : b.val ≠ 0) :
    a % b
      = ok (⟨a.val % b.val, by
          have h1 := UScalar.hmax a; have h2 := UScalar.hmax b
          have h3 : a.val % b.val < b.val := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
          omega⟩ : Std.Usize) := by
  show a.rem b = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (bne_iff_ne.mpr hb)]
  have hva : a.bv.toNat = a.val := rfl
  have hvb : b.bv.toNat = b.val := rfl
  have hval : (a.bv.umod b.bv).toNat = a.val % b.val := by
    rw [BitVec.umod_eq, BitVec.umod_def, BitVec.toNat_ofNat, hva, hvb]
    apply Nat.mod_eq_of_lt
    have h1 := UScalar.hmax a; have h2 := UScalar.hmax b
    have h3 : a.val % b.val < b.val := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
    omega
  congr 1

/-- One step of the outer loop when `i < n`: it computes the body (which runs the
    inner loop from `i+1`, getting `n`, then computes `run_len = n - i` and
    `rem = run_len % 3`) and continues at the resulting state. -/
theorem outer_body_step (s : Slice Std.U8) (n i : Std.Usize)
    (hlen : n.val ≤ s.val.length) (hi : i.val < s.val.length)
    (hin : i.val < n.val)
    (heq : ∀ (a b : ℕ) (ha : a < s.val.length) (hb : b < s.val.length),
      s.val[a]'ha = s.val[b]'hb) :
    is_decomposable_loop0.body s n false true i
      = ok (cont (if (n.val - i.val) % 3 = 2 then true else false,
          if (n.val - i.val) % 3 = 1 then false else true,
          n)) := by
  have hle : i.val + 1 ≤ n.val := Nat.succ_le_of_lt hin
  have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
    lt_of_le_of_lt hle (UScalar.hmax n)
  have hinU : i < n := hin
  unfold is_decomposable_loop0.body
  rw [if_pos hinU]
  -- Convert the whole do-block to explicit `>>=` form.
  show ((i + 1#usize) >>= fun j =>
        (is_decomposable_loop0_loop0 s n i j) >>= fun j1 =>
          ((j1 - i) >>= fun run_len =>
            (run_len % 3#usize) >>= fun rem =>
              if rem = 1#usize then ok (cont (false, false, j1))
              else if rem = 2#usize then ok (cont (true, true, j1))
              else ok (cont (false, true, j1))))
      = ok (cont (if (n.val - i.val) % 3 = 2 then true else false,
          if (n.val - i.val) % 3 = 1 then false else true, n))
  rw [show (i + 1#usize : Result (Std.Usize))
        = ok (⟨i.val + 1, hb⟩ : Std.Usize) from add_one_ok i hb, bind_tc_ok]
  rw [show is_decomposable_loop0_loop0 s n i (⟨i.val + 1, hb⟩ : Std.Usize)
        = ok n from
      inner_loop_eq s n i (⟨i.val + 1, hb⟩ : Std.Usize) hlen hi heq
        (n.val - (i.val + 1)) (⟨i.val + 1, hb⟩ : Std.Usize)
        (by show i.val + 1 + (n.val - (i.val + 1)) = n.val; omega), bind_tc_ok]
  have hsub : (n - i : Result Std.Usize) = ok (⟨n.val - i.val, by
      have := UScalar.hmax n; have := UScalar.hmax i; omega⟩ : Std.Usize) := sub_ok n i (by omega)
  rw [hsub, bind_tc_ok]
  set rm : Std.Usize := ⟨n.val - i.val, by
      have := UScalar.hmax n; have := UScalar.hmax i; omega⟩ with hrm
  have hmod : rm % 3#usize
      = ok (⟨(n.val - i.val) % 3, by
          have := UScalar.hmax n; have := UScalar.hmax i
          have h3 : (n.val - i.val) % 3 < 3 := Nat.mod_lt _ (by norm_num)
          omega⟩ : Std.Usize) := by
    apply mod_ok
    show (3#usize).val ≠ 0
    decide
  rw [hmod, bind_tc_ok]
  -- now the if-branches on rem = (n.val - i.val) % 3
  set rq : Std.Usize := ⟨(n.val - i.val) % 3, by
      have := UScalar.hmax n; have := UScalar.hmax i
      have h3 : (n.val - i.val) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega⟩ with hrq
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have h2 : (2#usize : Std.Usize).val = 2 := rfl
  rcases (by omega : (n.val - i.val) % 3 = 0 ∨ (n.val - i.val) % 3 = 1 ∨ (n.val - i.val) % 3 = 2)
      with hc | hc | hc
  · have hrv : rq.val = (n.val - i.val) % 3 := rfl
    have e1 : ¬ (rq = 1#usize) := by
      intro h; have := congrArg UScalar.val h; rw [h1] at this; omega
    have e2 : ¬ (rq = 2#usize) := by
      intro h; have := congrArg UScalar.val h; rw [h2] at this; omega
    rw [if_neg e1, if_neg e2, hc]; norm_num
  · have hrv : rq.val = (n.val - i.val) % 3 := rfl
    have e1 : (rq = 1#usize) := by
      apply UScalar.val_eq_imp_iff.mpr; rw [h1]; exact hc
    rw [if_pos e1, hc]; norm_num
  · have hrv : rq.val = (n.val - i.val) % 3 := rfl
    have e2 : (rq = 2#usize) := by
      apply UScalar.val_eq_imp_iff.mpr; rw [h2]; exact hc
    have e1 : ¬ (rq = 1#usize) := by
      intro h; have := congrArg UScalar.val h; rw [h1] at this; omega
    rw [if_neg e1, if_pos e2, hc]; norm_num

/-- The full outer loop, started at `i = 0` with the initial booleans, runs once
    (since `0 < n`) and then terminates at `i = n`. It yields the pair
    `(First, Second)` where `First = if n%3=2 then true else false` and
    `Second = if n%3=1 then false else true`. -/
theorem outer_loop_eq (s : Slice Std.U8) (n : Std.Usize)
    (hlen : 1 ≤ n.val) (hnlen : n.val ≤ s.val.length)
    (heq : ∀ (a b : ℕ) (ha : a < s.val.length) (hb : b < s.val.length),
      s.val[a]'ha = s.val[b]'hb) :
    is_decomposable_loop0 s n false true 0#usize
      = ok (if n.val % 3 = 2 then true else false,
            if n.val % 3 = 1 then false else true) := by
  have hz0 : (0#usize : Std.Usize).val = 0 := rfl
  have hi0 : (0#usize : Std.Usize).val < n.val := by rw [hz0]; omega
  have hi0len : (0#usize : Std.Usize).val < s.val.length := by rw [hz0]; omega
  have hbody : is_decomposable_loop0.body s n false true (0#usize)
      = ok (cont (if n.val % 3 = 2 then true else false,
          if n.val % 3 = 1 then false else true, n)) := by
    have h := outer_body_step s n (0#usize) hnlen hi0len hi0 heq
    rw [hz0, Nat.sub_zero] at h
    exact h
  have hbody2 : is_decomposable_loop0.body s n
      (if n.val % 3 = 2 then true else false)
      (if n.val % 3 = 1 then false else true) n
      = ok (done (if n.val % 3 = 2 then true else false,
          if n.val % 3 = 1 then false else true)) := by
    unfold is_decomposable_loop0.body
    rw [if_neg (lt_irrefl n)]
  have hloop : loop (fun st => is_decomposable_loop0.body s n st.1 st.2.1 st.2.2)
        (if n.val % 3 = 2 then true else false,
          if n.val % 3 = 1 then false else true, n)
      = ok (if n.val % 3 = 2 then true else false,
          if n.val % 3 = 1 then false else true) := by
    unfold loop
    rw [hbody2]
    exact bind_tc_ok _ _
  unfold is_decomposable_loop0
  rw [Aeneas.Std.loop]
  simp only []
  rw [hbody]
  exact (bind_tc_ok _ _).trans hloop

end Aegis.IsDecomposable

end -- Aegis.IsDecomposable.InnerLoop

/-!
# Specifications of `Aegis.IsDecomposable.is_decomposable`

LeetCode problem `check-if-string-is-decomposable-into-value-equal-substrings`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsDecomposable

  def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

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

  def RunLens (l : List Std.U8) : List ℕ := runScan none [] l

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
    sorry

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

  /-- Injectivity of the `ok` constructor on `Result`. -/
  theorem result_ok_inj {α : Type*} {a b : α}
      (h : (ok a : Result α) = ok b) : a = b :=
    ok.injEq.mp h

  /-- If all bytes of s are equal, then whenever the function returns a result r, r = true if and only if len(s) mod 3 = 2.
    Preconditions: 1 <= len(s) <= 1000 and for every i with 0 <= i < len(s), s[i] is one of the ASCII byte values for the digits '0' through '9'. -/
  theorem spec_7 (s : Slice Std.U8)
      (hlen : 1 ≤ s.val.length) (hlen' : s.val.length ≤ 1000)
      (hdig : ∀ (i : ℕ) (hi : i < s.val.length), IsDigit (s.val[i]'hi))
      (heq : AllEqual s.val) :
      ∀ (r : Bool), Aegis.IsDecomposable.is_decomposable s = ok r →
        (r = true ↔ s.val.length % 3 = 2) := by
    intro r hr
    have hval : (Slice.len s).val = s.val.length := rfl
    have hloop : Aegis.IsDecomposable.is_decomposable_loop0 s (Slice.len s)
        false true 0#usize
        = ok (if (Slice.len s).val % 3 = 2 then true else false,
              if (Slice.len s).val % 3 = 1 then false else true) :=
      Aegis.IsDecomposable.outer_loop_eq s (Slice.len s)
        (by rw [hval]; omega) (by rw [hval])
        (fun a b ha hb => heq a ha b hb)
    -- Unfold `is_decomposable` in the hypothesis.
    set f : Bool × Bool → Result Bool :=
      fun p => if p.2 = true then ok p.1 else ok false with hf
    have hdef : Aegis.IsDecomposable.is_decomposable s
        = Aegis.IsDecomposable.is_decomposable_loop0 s (Slice.len s) false true 0#usize >>= f :=
      rfl
    have hrw : Aegis.IsDecomposable.is_decomposable s
        = ok (if (if (Slice.len s).val % 3 = 1 then false else true)
              then (if (Slice.len s).val % 3 = 2 then true else false) else false) := by
      rw [hdef, hloop, bind_tc_ok]
      rcases (by omega : (Slice.len s).val % 3 = 0 ∨ (Slice.len s).val % 3 = 1 ∨
          (Slice.len s).val % 3 = 2) with hc | hc | hc <;>
        rw [hc] <;> congr 1
    rw [hrw] at hr
    -- Now `hr : ok (...) = ok r`, so the booleans are equal.
    have hb : (if (if (Slice.len s).val % 3 = 1 then false else true)
              then (if (Slice.len s).val % 3 = 2 then true else false) else false) = r :=
      result_ok_inj hr
    -- Case split on `s.val.length % 3`.
    have hcases : s.val.length % 3 = 0 ∨ s.val.length % 3 = 1 ∨ s.val.length % 3 = 2 := by
      omega
    rcases hcases with hc | hc | hc
    · -- mod 0: Second = true, First = false ⇒ result false
      have hsl : (Slice.len s).val % 3 = 0 := by rw [hval]; exact hc
      have hval2 : (if (if (Slice.len s).val % 3 = 1 then false else true)
              then (if (Slice.len s).val % 3 = 2 then true else false) else false) = false := by
        rw [hsl]; decide
      have hrfalse : r = false := hb.symm.trans hval2
      subst hrfalse
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · -- mod 1: Second = false ⇒ result false
      have hsl : (Slice.len s).val % 3 = 1 := by rw [hval]; exact hc
      have hval2 : (if (if (Slice.len s).val % 3 = 1 then false else true)
              then (if (Slice.len s).val % 3 = 2 then true else false) else false) = false := by
        rw [hsl]; decide
      have hrfalse : r = false := hb.symm.trans hval2
      subst hrfalse
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · -- mod 2: Second = true, First = true ⇒ result true
      have hsl : (Slice.len s).val % 3 = 2 := by rw [hval]; exact hc
      have hval2 : (if (if (Slice.len s).val % 3 = 1 then false else true)
              then (if (Slice.len s).val % 3 = 2 then true else false) else false) = true := by
        rw [hsl]; decide
      have hrtrue : r = true := hb.symm.trans hval2
      subst hrtrue
      constructor
      · intro _; trivial
      · intro _; rfl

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
