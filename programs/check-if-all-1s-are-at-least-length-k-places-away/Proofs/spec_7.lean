import Aegis.KLengthApart.Code.Funs

/-
Proof of `spec_7` (check-if-all-1s-are-at-least-length-k-places-away).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.KLengthApart.Proof

/-!
Proof of spec_7 for `Aegis.KLengthApart.k_length_apart`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.KLengthApart

namespace AegisSpec.KLengthApart.Dev

def len (nums : Slice Std.I64) : ℕ := nums.val.length
def vals (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)
def entry (nums : Slice Std.I64) (i : ℕ) : ℤ := (vals nums).getD i 0

/-- One-step unfolding of a `loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    loop body s =
      (do let r ← body s;
          match r with
            | ControlFlow.cont x => loop body x
            | ControlFlow.done x => ok x) := by
  conv_lhs => rw [loop]
  rfl

/-- A coerced I64 entry equals `1#i64` iff its integer value is `1`. -/
theorem i64_eq_one_iff (x : IScalar IScalarTy.I64) :
    (x = (1#i64 : IScalar IScalarTy.I64)) ↔ x.val = 1 := by
  constructor
  · intro h
    rw [h]
    show ((1 : BitVec 64)).toInt = 1
    decide
  · intro h
    have hx : x.bv.toInt = (1 : BitVec 64).toInt := by
      change x.bv.toInt = 1
      simpa using h
    have : x.bv = (1 : BitVec 64) := BitVec.eq_of_toInt_eq hx
    exact congrArg IScalar.mk this

/-- Index access lemma. -/
theorem index_usize_eq (v : Slice Std.I64) (i : Usize) (h : i < v.len) :
    v.index_usize i = ok (v.val[i.val]) := by
  have h' : (i.val : ℕ) < v.val.length := by simpa [Slice.len] using h
  unfold Slice.index_usize
  rw [show v[i]? = some (v.val[i.val]) from by
    show v.val[i.val]? = some (v.val[i.val])
    rw [List.getElem?_eq_getElem h']]
  rfl

/-- The entry at an in-bounds index equals the integer value of the slice element. -/
theorem entry_eq_val (nums : Slice Std.I64) (i : ℕ) (h : i < nums.val.length) :
    entry nums i = (nums.val[i] : Std.I64).val := by
  unfold entry vals
  have hmap : i < (nums.val.map (fun x => x.val)).length := by
    simpa using h
  rw [List.getD_eq_getElem _ _ hmap, List.getElem_map]

/-- The boolean computed by folding over a list of entries. -/
def computeStep (k : ℤ) (acc : ℤ × Bool) (v : ℤ) : ℤ × Bool :=
  match acc with
  | (gp, bk) => if v = 1 then (0, if gp < k then false else bk) else (gp + 1, bk)

def compute (k : ℤ) (L : List ℤ) (gap : ℤ) (ok : Bool) : Bool :=
  (L.foldl (computeStep k) (gap, ok)).2

/-- `tryMk` of an in-bounds value is `ok`. -/
theorem tryMk_eq_ok (ty : UScalarTy) (m : ℕ) (h : m < 2 ^ ty.numBits) :
    UScalar.tryMk ty m = ok ⟨m, h⟩ := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [UScalar.check_bounds, decide_eq_true_eq, dif_pos h]
  rfl

/-- The successor index in the monad has value `i.val + 1`. -/
theorem usize_succ_eq (i : Std.Usize)
    (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1, h⟩ : Std.Usize) := by
  show UScalar.tryMk UScalarTy.Usize (i.val + (1#usize : Std.Usize).val) = ok ⟨i.val + 1, h⟩
  have : (1#usize : Std.Usize).val = 1 := rfl
  rw [this]
  exact tryMk_eq_ok UScalarTy.Usize (i.val + 1) h

/-- The integer value of `ofIntCore` on an in-range integer recovers that integer. -/
theorem val_ofIntCore (x : ℤ)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x h).val = x := by
  rw [show (IScalar.ofIntCore x h).val
        = (BitVec.ofInt IScalarTy.I64.numBits x).toInt from rfl]
  rw [BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := h
  have hb : IScalarTy.I64.numBits = 64 := by decide
  rw [hb] at h1 h2 ⊢
  exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)

/-- The arithmetic step in the monad, stated existentially on the result value. -/
theorem i64_add_one_eq (gap : Std.I64)
    (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ gap.val + 1 ∧
         gap.val + 1 < 2 ^ (IScalarTy.I64.numBits - 1)) :
    ∃ w : Std.I64, (gap + 1#i64 : Result Std.I64) = ok w ∧ w.val = gap.val + 1 := by
  refine ⟨IScalar.ofIntCore (gap.val + 1) h, ?_, ?_⟩
  show IScalar.tryMk IScalarTy.I64 (gap.val + (1#i64 : Std.I64).val) = _
  have hval : (1#i64 : Std.I64).val = 1 := rfl
  rw [hval]
  unfold IScalar.tryMk IScalar.tryMkOpt
  simp only [IScalar.check_bounds, decide_eq_true_eq, dif_pos h]
  rfl
  exact val_ofIntCore (gap.val + 1) h

/-- Pure recursive evaluation of the loop state. -/
def loopVal (nums : Slice Std.I64) (k : ℤ) (n : ℕ) : ℕ → ℤ → Bool → Bool :=
  fun idx gap ok =>
    if h : idx < n then
      let v := entry nums idx
      loopVal nums k n (idx + 1) (if v = 1 then 0 else gap + 1)
        (if v = 1 then (if gap < k then false else ok) else ok)
    else ok
  termination_by idx => n - idx
  decreasing_by omega

/-- Unfolding when the index is in bounds. -/
theorem loopVal_lt (nums : Slice Std.I64) (k : ℤ) (n : ℕ) (i : ℕ) (gap : ℤ) (ok : Bool)
    (h : i < n) :
    loopVal nums k n i gap ok =
      let v := entry nums i
      loopVal nums k n (i + 1) (if v = 1 then 0 else gap + 1)
        (if v = 1 then (if gap < k then false else ok) else ok) := by
  conv_lhs => rw [loopVal]
  simp only [dif_pos h]

/-- Unfolding when the index is out of bounds. -/
theorem loopVal_ge (nums : Slice Std.I64) (k : ℤ) (n : ℕ) (i : ℕ) (gap : ℤ) (ok : Bool)
    (h : ¬ i < n) :
    loopVal nums k n i gap ok = ok := by
  conv_lhs => rw [loopVal]
  simp only [dif_neg h]

/-- The "all consecutive ones are farther than `k`" condition for the suffix
starting at `idx`, given a carried gap count `gap`. -/
def SuffixGood (nums : Slice Std.I64) (k : ℤ) (n : ℕ) (idx : ℕ) (gap : ℤ) : Prop :=
  ∀ p : ℕ, idx ≤ p → p < n → entry nums p = 1 →
    (∀ q : ℕ, idx ≤ q → q < p → entry nums q = 1 → (p : ℤ) - q > k) ∧
      (if (∀ q : ℕ, idx ≤ q → q < p → entry nums q ≠ 1)
        then gap + ((p : ℤ) - idx) ≥ k else True)

/-- The suffix condition propagates from `idx` to `idx + 1`.  If the carried
gap is already `≥ k` after a one, the next state carries gap `0`; otherwise the
gap increments by one. -/
theorem SuffixGood_tail (nums : Slice Std.I64) (k : ℤ) (n : ℕ) (idx : ℕ) (gap : ℤ)
    (hgood : SuffixGood nums k n idx gap) :
    (entry nums idx = 1 → SuffixGood nums k n (idx + 1) 0) ∧
      (entry nums idx ≠ 1 → SuffixGood nums k n (idx + 1) (gap + 1)) := by
  constructor
  · -- entry at idx is a one: next gap is 0
    intro hv1 p hp1 hp2 hp3
    obtain ⟨hprev, hfirst⟩ := hgood p (by omega) hp2 hp3
    refine ⟨fun q hq1 hq2 hq3 => hprev q (by omega) hq2 hq3, ?_⟩
    by_cases hnone : ∀ q : ℕ, idx + 1 ≤ q → q < p → entry nums q ≠ 1
    · -- no one in [idx+1, p); then idx is the previous one, so p - idx > k
      rw [if_pos hnone]
      -- use the first conjunct: distance to idx > k  (idx is a one in [idx, p))
      have hd : (p : ℤ) - idx > k := hprev idx (le_refl idx) (by omega) hv1
      have hcast : ((idx + 1 : ℕ) : ℤ) = (idx : ℤ) + 1 := by push_cast; ring
      have hge : (p : ℤ) - ((idx + 1 : ℕ) : ℤ) ≥ k := by rw [hcast]; linarith
      simpa using hge
    · rw [if_neg hnone]; trivial
  · -- entry at idx is not a one: next gap is gap + 1
    intro hv1 p hp1 hp2 hp3
    obtain ⟨hprev, hfirst⟩ := hgood p (by omega) hp2 hp3
    have hcast : ((idx + 1 : ℕ) : ℤ) = (idx : ℤ) + 1 := by push_cast; ring
    constructor
    · intro q hq1 hq2 hq3
      exact hprev q (by omega) hq2 hq3
    · by_cases hnone1 : ∀ q : ℕ, idx + 1 ≤ q → q < p → entry nums q ≠ 1
      · have hnone0 : ∀ q : ℕ, idx ≤ q → q < p → entry nums q ≠ 1 := by
          intro q hq1 hq2 hq3
          rcases Nat.lt_or_ge idx q with h | h
          · exact hnone1 q h hq2 hq3
          · have hqe : q = idx := by omega
            exact hv1 (hqe ▸ hq3)
        rw [if_pos hnone1]
        rw [if_pos hnone0] at hfirst
        linarith
      · have hnone0 : ¬ (∀ q : ℕ, idx ≤ q → q < p → entry nums q ≠ 1) := by
          intro hall
          apply hnone1
          intro q hq1 hq2 hq3
          rcases Nat.lt_or_ge idx q with h | h
          · exact hall q (by omega) hq2 hq3
          · exact hall q (by omega) hq2 hq3
        rw [if_neg hnone1]; trivial

/-- `loopVal` returns `true` exactly when the carried `ok` is true and the
suffix from the current index satisfies `SuffixGood`. -/
theorem loopVal_eq_true_iff (nums : Slice Std.I64) (k : ℤ) (n : ℕ) :
    ∀ (d : ℕ) (idx : ℕ), n - idx ≤ d → ∀ (gap : ℤ) (ok : Bool),
      (loopVal nums k n idx gap ok = true ↔ (ok = true ∧ SuffixGood nums k n idx gap)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro idx hd gap ok
    by_cases hlt : idx < n
    · -- in bounds: unfold one step
      have hv := loopVal_lt nums k n idx gap ok hlt
      have hIHs : ∀ (gap' : ℤ) (ok' : Bool),
          (loopVal nums k n (idx + 1) gap' ok' = true ↔
            (ok' = true ∧ SuffixGood nums k n (idx + 1) gap')) := by
        intro gap' ok'
        have hpos : 0 < n - idx := Nat.sub_pos_of_lt hlt
        have hdpos : 1 ≤ d := lt_of_lt_of_le hpos hd
        have hlt_d : d - 1 < d := Nat.sub_lt hdpos (Nat.one_pos)
        have hle_d : n - (idx + 1) ≤ d - 1 := by omega
        exact IH (d - 1) hlt_d (idx + 1) hle_d gap' ok'
      by_cases hv1 : entry nums idx = 1
      · -- a one at idx
        rw [hv]
        simp only [hv1, if_true]
        constructor
        · intro hT
          -- gap must be ≥ k, otherwise ok becomes false
          have hgk : k ≤ gap := by
            by_contra hcon
            push_neg at hcon
            have hno : (if gap < k then false else ok) = false := by simp [hcon]
            have hgood := (hIHs 0 (if gap < k then false else ok)).mp hT
            rw [hno] at hgood
            exact absurd hgood.1 (by decide)
          have hrec := (hIHs 0 (if gap < k then false else ok))
          have hgood := hrec.mp hT
          refine ⟨by simpa [hgk] using hgood.1, ?_⟩
          -- build SuffixGood idx gap from SuffixGood (idx+1) 0
          intro p hp1 hp2 hp3
          rcases Nat.lt_or_ge idx p with hidxp | hidxp
          · -- p > idx
            have hp1' : idx + 1 ≤ p := hidxp
            obtain ⟨hprev, hfirst⟩ := hgood.2 p hp1' hp2 hp3
            constructor
            · -- previous-one condition for q in [idx, p)
              intro q hq1 hq2 hq3
              rcases Nat.lt_or_ge idx q with hqidx | hqidx
              · -- q > idx, use hprev
                exact hprev q hqidx hq2 hq3
              · -- q = idx
                have hq_eq : q = idx := by omega
                rw [hq_eq]
                -- need p - idx > k
                by_cases hex : ∃ r : ℕ, idx + 1 ≤ r ∧ r < p ∧ entry nums r = 1
                · obtain ⟨r0, hr0a, hr0b, hr0c⟩ := hex
                  have hd1 : (p : ℤ) - r0 > k := hprev r0 hr0a hr0b hr0c
                  have hd2 : (r0 : ℤ) > (idx : ℤ) := by
                    exact_mod_cast (by omega : idx < r0)
                  linarith
                · -- no one in (idx+1, p): use hfirst
                  push_neg at hex
                  rw [if_pos hex] at hfirst
                  -- hfirst : 0 + (p - (idx+1)) ≥ k  (gap here is 0)
                  have hge2 : (p : ℤ) - idx ≥ k + 1 := by
                    have hcast : ((idx + 1 : ℕ) : ℤ) = (idx : ℤ) + 1 := by push_cast; ring
                    rw [hcast] at hfirst
                    omega
                  linarith
            · -- second conjunct: if no one in [idx,p) then gap+(p-idx)≥k
              -- but entry idx = 1 and idx ∈ [idx,p), so condition is false → True
              rw [if_neg (fun hnone => hnone idx (le_refl idx) hidxp hv1)]; trivial
          · -- p = idx
            have hpeq : p = idx := by omega
            refine ⟨fun q hq1 hq2 hq3 => ?_, ?_⟩
            · omega
            · have hnone : ∀ q : ℕ, idx ≤ q → q < p → entry nums q ≠ 1 := by
                intro q hq1 hq2 hq3
                omega
              rw [if_pos hnone]
              have hpp : (p : ℤ) = (idx : ℤ) := by exact_mod_cast hpeq
              simp only [hpp, sub_self, add_zero]
              exact hgk
        · intro hT
          obtain ⟨hok, hgood⟩ := hT
          have hgk : k ≤ gap := by
            have hbad := hgood idx (le_refl idx) hlt hv1
            have hcond : ∀ q : ℕ, idx ≤ q → q < idx → entry nums q ≠ 1 := by
              intro q hq1 hq2; omega
            have hz := hbad.2
            rw [if_pos hcond] at hz
            simp only [sub_self, add_zero] at hz
            exact hz
          have htail := (SuffixGood_tail nums k n idx gap hgood).1 hv1
          have hno : (if gap < k then false else ok) = ok := by simp [hgk]
          rw [hno]
          apply (hIHs 0 ok).mpr
          exact ⟨hok, htail⟩
      · -- a zero at idx
        rw [hv]
        simp only [hv1, if_false]
        constructor
        · intro hT
          have hgood := (hIHs (gap + 1) ok).mp hT
          refine ⟨by simpa using hgood.1, ?_⟩
          intro p hp1 hp2 hp3
          have hidxp : idx < p := by
            rcases Nat.lt_or_ge idx p with h | h
            · exact h
            · have hpeq : p = idx := by omega
              exact absurd (hpeq ▸ hp3) hv1
          obtain ⟨hprev, hfirst⟩ := hgood.2 p (by omega) hp2 hp3
          constructor
          · intro q hq1 hq2 hq3
            rcases Nat.lt_or_ge idx q with h | h
            · exact hprev q h hq2 hq3
            · have hqe : q = idx := by omega
              exact absurd (hqe ▸ hq3) hv1
          · by_cases hnone : ∀ q : ℕ, idx + 1 ≤ q → q < p → entry nums q ≠ 1
            · -- goal condition: ∀ q, idx≤q→q<p→entry q≠1, true since idx case is covered by hv1
              have hgoalcond : ∀ q : ℕ, idx ≤ q → q < p → entry nums q ≠ 1 := by
                intro q hq1 hq2 hq3
                rcases Nat.lt_or_ge idx q with h | h
                · exact hnone q h hq2 hq3
                · have hqe : q = idx := by omega
                  rw [hqe] at hq3
                  exact absurd hq3 hv1
              rw [if_pos hgoalcond]
              rw [if_pos hnone] at hfirst
              -- hfirst : (gap+1) + (p - (idx+1)) ≥ k  (gap here is gap+1 at idx+1)
              have hpe : idx < p := by omega
              have hcast : ((idx + 1 : ℕ) : ℤ) = (idx : ℤ) + 1 := by push_cast; ring
              rw [hcast] at hfirst
              omega
            · -- hnone false: there is a one in [idx+1, p), so goal condition false
              rw [if_neg (fun hgoalcond => hnone (fun r hr1 hr2 hr3 =>
                hgoalcond r (by omega) hr2 hr3))]; trivial
        · intro hT
          obtain ⟨hok, hgood⟩ := hT
          have htail := (SuffixGood_tail nums k n idx gap hgood).2 hv1
          apply (hIHs (gap + 1) ok).mpr
          exact ⟨hok, htail⟩
    · -- out of bounds
      have hge := loopVal_ge nums k n idx gap ok hlt
      have hS : SuffixGood nums k n idx gap := by
        intro p hp1 hp2 hp3
        exact absurd hp2 (by omega)
      rw [hge]
      constructor
      · intro hok; exact ⟨hok, hS⟩
      · intro h; exact h.1

set_option maxRecDepth 16384 in
/-- Characterization of the loop by its pure recursive counterpart. -/
theorem k_length_apart_loop_eq (nums : Slice Std.I64) (k : Std.I64) (n : Std.Usize)
    (hn : n.val ≤ nums.val.length)
    (hn64 : n.val ≤ 100000)
    (i : Std.Usize) (gap : Std.I64) (ok1 : Bool)
    (hgap : 0 ≤ gap.val)
    (hbound : ∀ j : ℕ, i.val ≤ j → j ≤ n.val → gap.val + (j - i.val : ℕ) < 2 ^ 63) :
    k_length_apart_loop nums k n i gap ok1
      = ok (loopVal nums k.val n.val i.val gap.val ok1) := by
  -- strong induction on n.val - i.val
  generalize hm : n.val - i.val = d
  induction d using Nat.strong_induction_on generalizing i gap ok1 with
  | _ d IH =>
    subst hm
    by_cases hlt : i.val < n.val
    · -- in bounds: one step
      have hilt : i.val < nums.val.length := by omega
      have hin : i < nums.len := by
        show i.val < nums.val.length; exact hilt
      -- index access
      have hidx : nums.index_usize i = ok (nums.val[i.val]) :=
        index_usize_eq nums i hin
      -- bounds for the successor index and for gap arithmetic
      have hub : ∀ j : ℕ, i.val + 1 ≤ j → j ≤ n.val →
          gap.val + (j - i.val : ℕ) < 2 ^ 63 := by
        intro j hj1 hj2
        have hb1 := hbound j (by omega) hj2
        have hb2 : (1 : ℕ) ≤ j - i.val := by omega
        omega
      -- successor index in bounds
      have hsucc : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        rw [hb]
        have h32 : (32 : ℕ) ≤ System.Platform.numBits := System.Platform.le_numBits
        have hle : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
          Nat.pow_le_pow_right (by norm_num) h32
        have hi100 : i.val + 1 ≤ 100001 := by omega
        have h2 : (100001 : ℕ) < 2 ^ 32 := by norm_num
        omega
      -- the value of the successor index projection
      have hbase : (⟨i.val + 1, hsucc⟩ : Std.Usize).val = i.val + 1 := rfl
      -- the condition on the entry value, as a decidable proposition in the body
      have hIn : i < n := hlt
      -- relate the I64-entry condition to the `entry` value used by `loopVal`
      have hcond : (nums.val[i.val]'hilt : Std.I64) = 1#i64 ↔ entry nums i.val = 1 := by
        rw [entry_eq_val nums i.val hilt]
        rw [i64_eq_one_iff]
      by_cases hv1 : (nums.val[i.val]'hilt : Std.I64) = 1#i64
      · -- entry value is 1
        have hsucc_eq : (i + 1#usize : Result Std.Usize)
            = ok (⟨i.val + 1, hsucc⟩ : Std.Usize) := by
          show UScalar.tryMk UScalarTy.Usize (i.val + (1#usize : Std.Usize).val)
            = ok ⟨i.val + 1, hsucc⟩
          have h1 : (1#usize : Std.Usize).val = 1 := rfl
          rw [h1]
          unfold UScalar.tryMk UScalar.tryMkOpt
          simp only [UScalar.check_bounds, decide_eq_true_eq, dif_pos hsucc]
          rfl
        by_cases hg : gap < k
        · -- gap < k : new ok = false
          have hbody : k_length_apart_loop.body nums k n i gap ok1
              = ok (ControlFlow.cont ((⟨i.val + 1, hsucc⟩ : Std.Usize),
                  0#i64, false)) := by
            unfold k_length_apart_loop.body
            rw [if_pos hIn]
            rw [show nums.index_usize i = ok (nums.val[i.val]'hilt) from hidx]
            rw [bind_ok, if_pos hv1, if_pos hg, bind_ok, bind_ok, hsucc_eq]
            exact bind_ok (⟨i.val + 1, hsucc⟩ : Std.Usize)
              (fun i2 => ok (ControlFlow.cont (i2, (0#i64 : Std.I64), false)))
          unfold k_length_apart_loop
          rw [loop_unfold]
          simp only []
          rw [hbody, loopVal_lt nums k.val n.val i.val gap.val ok1 hlt]
          have hentry : entry nums i.val = 1 := hcond.mp hv1
          have hgv : gap.val < k.val := hg
          simp only [hentry, if_true, if_pos hgv]
          simp only [bind_ok]
          exact IH (n.val - (i.val + 1)) (by omega) ⟨i.val + 1, hsucc⟩ 0#i64
            false (by norm_num)
            (by
              intro j hj1 hj2
              rw [hbase] at hj1
              have hb1 := hbound j (by omega) hj2
              show (0#i64).val + ↑(j - (i.val + 1)) < 2 ^ 63
              have h0 : (0#i64 : Std.I64).val = 0 := rfl
              have hji : (j - (i.val + 1) : ℕ) + 1 = j - i.val := by omega
              rw [h0]
              push_cast
              omega) rfl
        · -- gap ≥ k : new ok = ok1
          have hbody : k_length_apart_loop.body nums k n i gap ok1
              = ok (ControlFlow.cont ((⟨i.val + 1, hsucc⟩ : Std.Usize),
                  0#i64, ok1)) := by
            unfold k_length_apart_loop.body
            rw [if_pos hIn]
            rw [show nums.index_usize i = ok (nums.val[i.val]'hilt) from hidx]
            rw [bind_ok, if_pos hv1, if_neg hg, bind_ok, bind_ok, hsucc_eq]
            exact bind_ok (⟨i.val + 1, hsucc⟩ : Std.Usize)
              (fun i2 => ok (ControlFlow.cont (i2, (0#i64 : Std.I64), ok1)))
          unfold k_length_apart_loop
          rw [loop_unfold]
          simp only []
          rw [hbody, loopVal_lt nums k.val n.val i.val gap.val ok1 hlt]
          have hentry : entry nums i.val = 1 := hcond.mp hv1
          have hgv : ¬ gap.val < k.val := hg
          simp only [hentry, if_true, if_neg hgv]
          simp only [bind_ok]
          exact IH (n.val - (i.val + 1)) (by omega) ⟨i.val + 1, hsucc⟩ 0#i64
            ok1 (by norm_num)
            (by
              intro j hj1 hj2
              rw [hbase] at hj1
              have hb1 := hbound j (by omega) hj2
              have h0 : (0#i64 : Std.I64).val = 0 := rfl
              have hji : (j - (i.val + 1) : ℕ) + 1 = j - i.val := by omega
              rw [h0]
              push_cast
              omega) rfl
      · -- entry value is not 1
        have hgapbd : gap.val + 1 < 2 ^ 63 := by
          have hb1 := hbound (i.val + 1) (by omega) (by omega)
          have hb2 : ((i.val + 1) - i.val : ℕ) = 1 := by omega
          rw [hb2] at hb1
          have hb : IScalarTy.I64.numBits = 64 := by decide
          omega
        obtain ⟨w, hw_eq, hw_val⟩ := i64_add_one_eq gap (by
          have hb : IScalarTy.I64.numBits = 64 := by decide
          rw [hb] at *
          constructor <;> [skip; skip] <;> omega)
        have hsucc_eq : (i + 1#usize : Result Std.Usize)
            = ok (⟨i.val + 1, hsucc⟩ : Std.Usize) := by
          show UScalar.tryMk UScalarTy.Usize (i.val + (1#usize : Std.Usize).val)
            = ok ⟨i.val + 1, hsucc⟩
          have h1 : (1#usize : Std.Usize).val = 1 := rfl
          rw [h1]
          unfold UScalar.tryMk UScalar.tryMkOpt
          simp only [UScalar.check_bounds, decide_eq_true_eq, dif_pos hsucc]
          rfl
        have hbody : k_length_apart_loop.body nums k n i gap ok1
            = ok (ControlFlow.cont ((⟨i.val + 1, hsucc⟩ : Std.Usize), w, ok1)) := by
          unfold k_length_apart_loop.body
          rw [if_pos hIn]
          rw [show nums.index_usize i = ok (nums.val[i.val]'hilt) from hidx]
          rw [bind_ok, if_neg hv1]
          -- else block: let gap2 ← gap + 1#i64; ok (gap2, ok1)
          rw [hw_eq, bind_ok, bind_ok, hsucc_eq]
          exact bind_ok (⟨i.val + 1, hsucc⟩ : Std.Usize)
            (fun i2 => ok (ControlFlow.cont (i2, w, ok1)))
        unfold k_length_apart_loop
        rw [loop_unfold]
        simp only []
        rw [hbody, loopVal_lt nums k.val n.val i.val gap.val ok1 hlt]
        have hne : ¬ entry nums i.val = 1 := fun h => hv1 (hcond.mpr h)
        simp only [hne, if_false]
        simp only [bind_ok]
        have hIH := IH (n.val - (i.val + 1)) (by omega) ⟨i.val + 1, hsucc⟩ w ok1
          (by omega)
          (by
            intro j hj1 hj2
            rw [hbase] at hj1
            have hb1 := hbound j (by omega) hj2
            have hji : (j - (i.val + 1) : ℕ) + 1 = j - i.val := by omega
            omega) rfl
        have he2 : loop (fun x => k_length_apart_loop.body nums k n x.1 x.2.1 x.2.2)
            ((⟨i.val + 1, hsucc⟩ : Std.Usize), w, ok1)
            = k_length_apart_loop nums k n ⟨i.val + 1, hsucc⟩ w ok1 := rfl
        rw [he2]
        convert hIH using 3
        · exact hbase.symm
        · exact hw_val.symm
    · -- out of bounds: both sides are `ok`
      have hni : ¬ i < n := by
        intro h; exact hlt (by exact h)
      have hbody : k_length_apart_loop.body nums k n i gap ok1
          = ok (ControlFlow.done ok1) := by
        simp only [k_length_apart_loop.body]
        rw [if_neg hni]
      unfold k_length_apart_loop
      rw [loop_unfold]
      simp only []
      rw [hbody, loopVal_ge nums k.val n.val i.val gap.val ok1 hlt]
      show (ok (done ok1) : Result _) >>= _ = ok ok1
      exact bind_tc_ok (done ok1) _

/-- `SuffixGood` from the very start (with carried gap `k` and `ok = true`) is
equivalent to the `ZeroTail` property. -/
theorem SuffixGood_zero_iff_zeroTail (nums : Slice Std.I64) (k : ℤ) (n : ℕ)
    (hn : n ≤ nums.val.length)
    (hbin : ∀ i : ℕ, i < n → entry nums i = 0 ∨ entry nums i = 1) :
    SuffixGood nums k n 0 k ↔
      (∀ i : ℕ, i < n → entry nums i = 1 →
        ∀ d : ℕ, 1 ≤ d → (d : ℤ) ≤ k → i + d < n → entry nums (i + d) = 0) := by
  constructor
  · intro hgood i hi hi1 d hd1 hdk hid
    by_contra hne
    have hpd : (i + d) < n := hid
    have hp1 : entry nums (i + d) = 1 := by
      have hor := hbin (i + d) hpd
      cases hor with
      | inl h0 => exact absurd h0 hne
      | inr h1 => exact h1
    obtain ⟨hprev, _⟩ := hgood (i + d) (by omega) hpd hp1
    have hq : entry nums i = 1 := hi1
    have := hprev i (by omega) (by omega) hq
    have hcast : ((i + d : ℕ) : ℤ) - (i : ℤ) = (d : ℤ) := by push_cast; ring
    rw [hcast] at this
    linarith
  · intro hzero p hp1 hpn hp3
    refine ⟨?_, ?_⟩
    · intro q hq1 hqp hq3
      by_contra hcon
      push_neg at hcon
      have hd1 : 1 ≤ p - q := by omega
      have hqpn : q + (p - q) = p := by omega
      have hdk : ((p - q : ℕ) : ℤ) ≤ k := by
        have hpc : ((p : ℕ) : ℤ) - (q : ℤ) ≤ k := hcon
        have hcast : ((p - q : ℕ) : ℤ) = (p : ℤ) - (q : ℤ) := by
          have hle : q ≤ p := by omega
          push_cast [Nat.cast_sub hle]; ring
        rw [hcast]; exact hpc
      have hqd : q + (p - q) < n := by omega
      have hqn : q < n := by omega
      have hz := hzero q hqn hq3 (p - q) hd1 hdk hqd
      rw [hqpn] at hz
      rw [hz] at hp3
      exact absurd hp3 (by decide)
    · by_cases hnone : ∀ q : ℕ, 0 ≤ q → q < p → entry nums q ≠ 1
      · rw [if_pos hnone]
        have hcast : ((0 : ℕ) : ℤ) = 0 := by norm_num
        rw [hcast]; linarith
      · rw [if_neg hnone]; trivial

end AegisSpec.KLengthApart.Dev

end -- Aegis.KLengthApart.Proof

/-!
# Specifications of `Aegis.KLengthApart.k_length_apart`

LeetCode problem `check-if-all-1s-are-at-least-length-k-places-away`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.KLengthApart

  namespace AegisSpec.KLengthApart

  def len (nums : Slice Std.I64) : ℕ := nums.val.length

  def vals (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)

  def entry (nums : Slice Std.I64) (i : ℕ) : ℤ := (vals nums).getD i 0

  def isOne (nums : Slice Std.I64) (i : ℕ) : Prop := entry nums i = 1

  def binary (nums : Slice Std.I64) : Prop :=
    ∀ i : ℕ, i < len nums → entry nums i = 0 ∨ entry nums i = 1

  def KAPart (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∀ (i j : ℕ), i < j → j < len nums → isOne nums i → isOne nums j →
      (j : ℤ) - (i : ℤ) > k

  def KClose (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∃ (i j : ℕ), i < j ∧ j < len nums ∧ isOne nums i ∧ isOne nums j ∧
      (j : ℤ) - (i : ℤ) ≤ k

  def AtMostOne (nums : Slice Std.I64) : Prop :=
    ∀ (i j : ℕ), i < len nums → j < len nums → isOne nums i → isOne nums j → i = j

  def ZeroTail (nums : Slice Std.I64) (k : ℤ) : Prop :=
    ∀ i : ℕ, i < len nums → isOne nums i →
      ∀ d : ℕ, 1 ≤ d → (d : ℤ) ≤ k → i + d < len nums → entry nums (i + d) = 0

  def Consecutive (nums : Slice Std.I64) (i j : ℕ) : Prop :=
    i < j ∧ j < len nums ∧ isOne nums i ∧ isOne nums j ∧
      ∀ h : ℕ, i < h → h < j → ¬ isOne nums h

  def Padded (nums nums' : Slice Std.I64) (a b : ℕ) : Prop :=
    len nums' = a + len nums + b ∧
      (∀ i : ℕ, i < len nums → entry nums' (a + i) = entry nums i) ∧
      (∀ j : ℕ, j < a → entry nums' j = 0) ∧
      (∀ j : ℕ, a + len nums ≤ j → j < a + len nums + b → entry nums' j = 0)

  def IsRev (nums numsR : Slice Std.I64) : Prop :=
    len numsR = len nums ∧
      ∀ i : ℕ, i < len nums → entry numsR i = entry nums (len nums - 1 - i)

  def IsSub (nums sub : Slice Std.I64) (l r : ℕ) : Prop :=
    len sub = r - l + 1 ∧
      ∀ i : ℕ, i < r - l + 1 → entry sub i = entry nums (l + i)

  def OnesSubset (nums nums' : Slice Std.I64) : Prop :=
    len nums' = len nums ∧
      (∀ i : ℕ, i < len nums → entry nums' i = 0 ∨ entry nums' i = 1) ∧
      (∀ i : ℕ, i < len nums → isOne nums' i → isOne nums i)

  /-- The function returns a result r (not an error), and r = true if and only if for every pair of indices i, j with 0 <= i < j < n such that nums[i] = 1 and nums[j] = 1, we have j - i > k. Equivalently, r = false if and only if there exist two 1s whose index difference is at most k.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_1 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧
        (r = true ↔ KAPart nums k.val) ∧
        (r = false ↔ KClose nums k.val) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r ∧
          (r = true ↔ KAPart nums k.val) ∧
          (r = false ↔ KClose nums k.val)) := by
    sorry

  /-- For every nums and k satisfying the preconditions, the function returns a result r; it does not fail, panic, overflow, or return an error.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_2 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r) := by
    sorry

  /-- If k >= n - 1, then the function returns a result r and r = true if and only if nums contains at most one index i with nums[i] = 1.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_3 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hk : (len nums : ℤ) - 1 ≤ k.val) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ AtMostOne nums) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hk : (len nums : ℤ) - 1 ≤ k.val), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ AtMostOne nums)) := by
    sorry

  /-- Whenever the function returns a result r with r = false, there exist indices i < j such that nums[i] = 1, nums[j] = 1, j - i <= k, and no index h with i < h < j has nums[h] = 1 (that is, i and j are consecutive positions of 1 in nums).
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_4 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∀ r : Bool, k_length_apart nums k = ok r → r = false →
        ∃ (i j : ℕ), Consecutive nums i j ∧ (j : ℤ) - (i : ℤ) ≤ k.val := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∀ r : Bool, k_length_apart nums k = ok r → r = false →
          ∃ (i j : ℕ), Consecutive nums i j ∧ (j : ℤ) - (i : ℤ) ≤ k.val) := by
    sorry

  /-- If k_length_apart nums k2 returns a result r2 with r2 = true, then k_length_apart nums k1 returns a result r1 with r1 = true.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let k1 and k2 be integers with 0 <= k1 <= k2 <= n. -/
  theorem spec_5 (nums : Slice Std.I64) (k1 k2 : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hbin : binary nums)
      (hk1_lb : 0 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
      (hk2_ub : k2.val ≤ (len nums : ℤ)) :
      ∀ r2 : Bool, k_length_apart nums k2 = ok r2 → r2 = true →
        ∃ r1 : Bool, k_length_apart nums k1 = ok r1 ∧ r1 = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64) (k1 k2 : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hbin : binary nums)
        (hk1_lb : 0 ≤ k1.val) (hk12 : k1.val ≤ k2.val)
        (hk2_ub : k2.val ≤ (len nums : ℤ)), ∀ r2 : Bool, k_length_apart nums k2 = ok r2 → r2 = true →
          ∃ r1 : Bool, k_length_apart nums k1 = ok r1 ∧ r1 = true) := by
    sorry

  /-- Then k_length_apart nums k and k_length_apart nums' k return the same boolean result: both true or both false.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let a >= 0 and b >= 0, and let nums' be an array of length a + n + b with 1 <= len(nums') <= 100000 such that nums'[a + i] = nums[i] for 0 <= i < n, and nums'[j] = 0 for 0 <= j < a or a + n <= j < a + n + b. -/
  theorem spec_6 (nums nums' : Slice Std.I64) (k : Std.I64) (a b : ℕ)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hlen'_lb : 1 ≤ len nums') (hlen'_ub : len nums' ≤ 100000)
      (hpad : Padded nums nums' a b) :
      (∀ r : Bool, k_length_apart nums k = ok r →
          ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = r) ∧
        (∀ r' : Bool, k_length_apart nums' k = ok r' →
          ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r') := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums nums' : Slice Std.I64) (k : Std.I64) (a b : ℕ)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hlen'_lb : 1 ≤ len nums') (hlen'_ub : len nums' ≤ 100000)
        (hpad : Padded nums nums' a b), (∀ r : Bool, k_length_apart nums k = ok r →
            ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = r) ∧
          (∀ r' : Bool, k_length_apart nums' k = ok r' →
            ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r')) := by
    sorry

  /-- The function returns a result r and r = true if and only if for every index i with 0 <= i < n and nums[i] = 1, and for every d with 1 <= d <= k and i + d < n, we have nums[i + d] = 0.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_7 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ ZeroTail nums k.val) := by
    classical
    set n : Std.Usize := Slice.len nums with hn_def
    set r : Bool := Dev.loopVal nums k.val n.val 0 k.val true with hr_def
    -- bounds hypotheses
    have hnval : n.val = nums.val.length := rfl
    have hn_le : n.val ≤ nums.val.length := le_of_eq hnval
    have hn64 : n.val ≤ 100000 := by rw [hnval]; exact hlen_ub
    have hbound : ∀ j : ℕ, (0#usize).val ≤ j → j ≤ n.val →
        (k.val + ((j - (0#usize).val : ℕ) : ℤ)) < 2 ^ 63 := by
      intro j _ hjn
      have hj100 : j ≤ 100000 := by rw [hnval] at hjn; exact le_trans hjn hlen_ub
      have hk100 : k.val ≤ 100000 := by
        have hlen : (len nums : ℤ) = (nums.val.length : ℤ) := rfl
        rw [hlen] at hk_ub
        have : (k.val : ℤ) ≤ (100000 : ℤ) :=
          le_trans hk_ub (by exact_mod_cast hlen_ub)
        exact_mod_cast this
      have h0 : (0#usize : Std.Usize).val = 0 := rfl
      rw [h0]
      simp only [Nat.sub_zero]
      have hjnn : (j : ℤ) ≤ 100000 := by exact_mod_cast hj100
      have hknn : (0 : ℤ) ≤ k.val := hk_lb
      nlinarith [hknn, hjnn]
    -- the loop evaluates via the pure characterization
    have hloop : k_length_apart nums k = ok r := by
      show k_length_apart_loop nums k n (0#usize) k true = ok r
      exact Dev.k_length_apart_loop_eq nums k n hn_le hn64 (0#usize) k true hk_lb hbound
    refine ⟨r, hloop, ?_⟩
    -- r = true ↔ ZeroTail
    have hiff := (Dev.loopVal_eq_true_iff nums k.val n.val (d := n.val) 0
      (by omega) k.val true).mp
    have hsg : Dev.SuffixGood nums k.val n.val 0 k.val ↔
        (∀ i : ℕ, i < n.val → Dev.entry nums i = 1 →
          ∀ d : ℕ, 1 ≤ d → (d : ℤ) ≤ k.val → i + d < n.val →
            Dev.entry nums (i + d) = 0) :=
      Dev.SuffixGood_zero_iff_zeroTail nums k.val n.val hn_le
        (fun i hi => hbin i hi)
    constructor
    · intro hrT
      have hT : Dev.loopVal nums k.val n.val 0 k.val true = true := hr_def ▸ hrT
      obtain ⟨_, hgood⟩ := (Dev.loopVal_eq_true_iff nums k.val n.val (d := n.val) 0
        (by omega) k.val true).mp hT
      have hzero := hsg.mp hgood
      intro i hi his_one d hd1 hdk hid
      exact hzero i hi his_one d hd1 hdk hid
    · intro hzt
      have hzero : ∀ i : ℕ, i < n.val → Dev.entry nums i = 1 →
          ∀ d : ℕ, 1 ≤ d → (d : ℤ) ≤ k.val → i + d < n.val →
            Dev.entry nums (i + d) = 0 := hzt
      have hsgood := hsg.mpr hzero
      have hT : Dev.loopVal nums k.val n.val 0 k.val true = true :=
        (Dev.loopVal_eq_true_iff nums k.val n.val (d := n.val) 0 (by omega) k.val true).mpr
          ⟨rfl, hsgood⟩
      exact hT

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ ZeroTail nums k.val)) := by
    sorry

  /-- If k_length_apart nums k returns a result r0 with r0 = true, then k_length_apart (nums[l..r]) k returns a result r1 with r1 = true, where nums[l..r] is the contiguous subarray nums[l], nums[l+1], ..., nums[r].
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let l and r be indices with 0 <= l <= r < n and r - l + 1 >= k. -/
  theorem spec_8 (nums sub : Slice Std.I64) (k : Std.I64) (l r : ℕ)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hlr : l ≤ r) (hrn : r < len nums)
      (hkr : k.val ≤ ((r - l + 1 : ℕ) : ℤ))
      (hsub : IsSub nums sub l r) :
      ∀ r0 : Bool, k_length_apart nums k = ok r0 → r0 = true →
        ∃ r1 : Bool, k_length_apart sub k = ok r1 ∧ r1 = true := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums sub : Slice Std.I64) (k : Std.I64) (l r : ℕ)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hlr : l ≤ r) (hrn : r < len nums)
        (hkr : k.val ≤ ((r - l + 1 : ℕ) : ℤ))
        (hsub : IsSub nums sub l r), ∀ r0 : Bool, k_length_apart nums k = ok r0 → r0 = true →
          ∃ r1 : Bool, k_length_apart sub k = ok r1 ∧ r1 = true) := by
    sorry

  /-- Then k_length_apart nums k and k_length_apart rev(nums) k return the same boolean result.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let rev(nums) be the array of length n with rev(nums)[i] = nums[n - 1 - i] for 0 <= i < n. -/
  theorem spec_9 (nums numsR : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hrev : IsRev nums numsR) :
      (∀ r : Bool, k_length_apart nums k = ok r →
          ∃ r' : Bool, k_length_apart numsR k = ok r' ∧ r' = r) ∧
        (∀ r' : Bool, k_length_apart numsR k = ok r' →
          ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r') := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums numsR : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hrev : IsRev nums numsR), (∀ r : Bool, k_length_apart nums k = ok r →
            ∃ r' : Bool, k_length_apart numsR k = ok r' ∧ r' = r) ∧
          (∀ r' : Bool, k_length_apart numsR k = ok r' →
            ∃ r : Bool, k_length_apart nums k = ok r ∧ r = r')) := by
    sorry

  /-- If k_length_apart nums k returns a result r with r = true, then k_length_apart nums' k returns a result r' with r' = true.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. Let nums' be an array of length n such that for every i with 0 <= i < n, nums'[i] = 0 or 1, and if nums'[i] = 1 then nums[i] = 1 (so the 1s of nums' are a subset of the 1s of nums). -/
  theorem spec_10 (nums nums' : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hsub : OnesSubset nums nums') :
      ∀ r : Bool, k_length_apart nums k = ok r → r = true →
        ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = true := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums nums' : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hsub : OnesSubset nums nums'), ∀ r : Bool, k_length_apart nums k = ok r → r = true →
          ∃ r' : Bool, k_length_apart nums' k = ok r' ∧ r' = true) := by
    sorry

  /-- If there exists an index i with 0 <= i < n - 1 such that nums[i] = 1 and nums[i + 1] = 1, then the function returns a result r and r = true if and only if k = 0.
    Preconditions: Let n = len(nums). 1 <= n <= 100000; 0 <= k <= n; for every i with 0 <= i < n, nums[i] = 0 or nums[i] = 1. -/
  theorem spec_11 (nums : Slice Std.I64) (k : Std.I64)
      (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
      (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
      (hbin : binary nums)
      (hadj : ∃ i : ℕ, i + 1 < len nums ∧ isOne nums i ∧ isOne nums (i + 1)) :
      ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ k.val = 0) := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums : Slice Std.I64) (k : Std.I64)
        (hlen_lb : 1 ≤ len nums) (hlen_ub : len nums ≤ 100000)
        (hk_lb : 0 ≤ k.val) (hk_ub : k.val ≤ (len nums : ℤ))
        (hbin : binary nums)
        (hadj : ∃ i : ℕ, i + 1 < len nums ∧ isOne nums i ∧ isOne nums (i + 1)), ∃ r : Bool, k_length_apart nums k = ok r ∧ (r = true ↔ k.val = 0)) := by
    sorry

  end AegisSpec.KLengthApart
