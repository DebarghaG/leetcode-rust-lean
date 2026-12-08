import Aegis.IsBalanced.Code.Funs

/-
Proof of `spec_1` (balanced-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsBalancedSpec

/-!
Helper lemmas for the balanced-binary-tree specification.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsBalancedHelper

open Aegis.IsBalanced in
/-- Subtraction of two scalars, as a result, equals `ok` of the difference when
the difference is in range. -/
theorem sub_eq_ok (a b : Std.I64) (hlo : -2 ^ 63 ≤ (a:ℤ) - (b:ℤ))
    (hhi : (a:ℤ) - (b:ℤ) < 2 ^ 63) :
    ∃ m : Std.I64, a - b = ok m ∧ (m : ℤ) = (a:ℤ) - (b:ℤ) := by
  have hnb : IScalarTy.I64.numBits = 64 := by decide
  refine ⟨IScalar.ofIntCore ((a:ℤ) - (b:ℤ)) ⟨by rw [hnb]; omega, by rw [hnb]; omega⟩, ?_, ?_⟩
  · show IScalar.sub a b = _
    unfold IScalar.sub IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
    have hcond : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (a:ℤ) - (b:ℤ) ∧
        (a:ℤ) - (b:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
      rw [hnb]; simp only [decide_eq_true_eq]; constructor <;> omega
    rw [dif_pos hcond]
    rfl
  · exact IScalar.ofInt_val_eq
      ⟨by rw [hnb]; exact hlo, by rw [hnb]; exact hhi⟩

open Aegis.IsBalanced in
/-- Height of a node reduces to `combine` of its children's heights. -/
theorem height_node {v vl vr : Std.I64} {l r : Tree}
    (hvl : height l = ok vl) (hvr : height r = ok vr) :
    height (Tree.Node v l r) = combine vl vr := by
  simp only [height, hvl, hvr, Std.pure_bind]

open Aegis.IsBalanced in
/-- `imax` returns the larger argument. -/
theorem imax_eq (a b : Std.I64) : imax a b = ok (if b > a then b else a) := by
  unfold imax; split <;> rfl

open Aegis.IsBalanced in
/-- The coercion of the literal `1#i64` to ℤ. -/
theorem coe_one : ((1#i64 : Std.I64) : ℤ) = 1 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 1 (by decide))

open Aegis.IsBalanced in
/-- The coercion of the literal `(-1:ℤ)#i64` to ℤ. -/
theorem coe_neg_one : (((-1 : ℤ)#i64 : Std.I64) : ℤ) = -1 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 (-1) (by decide))

open Aegis.IsBalanced in
/-- The coercion of the literal `0#i64` to ℤ. -/
theorem coe_zero : ((0#i64 : Std.I64) : ℤ) = 0 :=
  IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 0 (by decide))

open Aegis.IsBalanced in
/-- `0#i64 ≤ a` iff `(0:ℤ) ≤ ↑a`. -/
theorem zero_le_iff (a : Std.I64) : (0#i64 : Std.I64) ≤ a ↔ (0:ℤ) ≤ (a:ℤ) := by
  rw [IScalar.le_equiv]; simp

open Aegis.IsBalanced in
/-- Comparison of scalars reduces to ℤ. -/
theorem le_iff (a b : Std.I64) : a ≤ b ↔ ((a:ℤ) ≤ (b:ℤ)) := IScalar.le_equiv a b

open Aegis.IsBalanced in
/-- `<` of scalars reduces to ℤ. -/
theorem lt_iff (a b : Std.I64) : a < b ↔ ((a:ℤ) < (b:ℤ)) := IScalar.lt_equiv a b

open Aegis.IsBalanced in
/-- Addition of two scalars, as a result, equals `ok` of the sum when the sum
is in range. -/
theorem add_eq_ok (a b : Std.I64) (hlo : -2 ^ 63 ≤ (a:ℤ) + (b:ℤ))
    (hhi : (a:ℤ) + (b:ℤ) < 2 ^ 63) :
    ∃ m : Std.I64, a + b = ok m ∧ (m : ℤ) = (a:ℤ) + (b:ℤ) := by
  have hnb : IScalarTy.I64.numBits = 64 := by decide
  refine ⟨IScalar.ofIntCore ((a:ℤ) + (b:ℤ)) ⟨by rw [hnb]; omega, by rw [hnb]; omega⟩, ?_, ?_⟩
  · show IScalar.add a b = _
    unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt IScalar.check_bounds
    have hcond : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (a:ℤ) + (b:ℤ) ∧
        (a:ℤ) + (b:ℤ) < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
      rw [hnb]; simp only [decide_eq_true_eq]; constructor <;> omega
    rw [dif_pos hcond]
    rfl
  · exact IScalar.ofInt_val_eq
      ⟨by rw [hnb]; exact hlo, by rw [hnb]; exact hhi⟩

open Aegis.IsBalanced in
/-- When the left height is negative, `combine` returns `-1`. -/
theorem combine_neg_lhs (lh rh : Std.I64) (h : lh < (0#i64 : Std.I64)) :
    combine lh rh = ok ((-1 : ℤ)#i64) := by
  simp only [combine, if_pos h]

open Aegis.IsBalanced in
/-- When the right height is negative, `combine` returns `-1`. -/
theorem combine_neg_rhs (lh rh : Std.I64) (h1 : ¬ lh < (0#i64 : Std.I64))
    (h2 : rh < (0#i64 : Std.I64)) :
    combine lh rh = ok ((-1 : ℤ)#i64) := by
  simp only [combine, if_neg h1, if_pos h2]

open Aegis.IsBalanced in
/-- `iabs a` succeeds, returning a nonnegative value equal to the integer
absolute value of `a`. -/
theorem iabs_eq_ok (a : Std.I64) (hlo : -2 ^ 63 < (a:ℤ)) (hhi : (a:ℤ) < 2 ^ 63) :
    ∃ m : Std.I64, iabs a = ok m ∧ (m : ℤ) = Int.natAbs (a : ℤ) := by
  unfold iabs
  by_cases hneg : a < (0#i64 : Std.I64)
  · rw [if_pos hneg]
    have hnegz : (a:ℤ) < 0 := by
      have := (lt_iff a (0#i64)).mp hneg; rwa [coe_zero] at this
    have hz : ((0#i64 : Std.I64):ℤ) = 0 := coe_zero
    have hb1 : -2 ^ 63 ≤ ((0#i64 : Std.I64):ℤ) - (a:ℤ) := by
      rw [hz]; omega
    have hb2 : ((0#i64 : Std.I64):ℤ) - (a:ℤ) < 2 ^ 63 := by
      rw [hz]; omega
    obtain ⟨m, hm, hmval⟩ := sub_eq_ok (0#i64) a hb1 hb2
    refine ⟨m, hm, ?_⟩
    rw [hmval, hz]
    omega
  · rw [if_neg hneg]
    refine ⟨a, rfl, ?_⟩
    have hge : (0:ℤ) ≤ (a:ℤ) := by
      have h0 : (0#i64 : Std.I64) ≤ a := not_lt.mp hneg
      have hh := (le_iff (0#i64) a).mp h0; rw [coe_zero] at hh; exact hh
    omega

open Aegis.IsBalanced in
/-- The positive branch of `combine`: both heights nonnegative and the
absolute difference at most 1. -/
theorem combine_pos (lh rh diff adiff : Std.I64)
    (hd : lh - rh = ok diff) (ha : iabs diff = ok adiff)
    (h1 : ¬ lh < (0#i64 : Std.I64)) (h2 : ¬ rh < (0#i64 : Std.I64))
    (h3 : ¬ (adiff > (1#i64 : Std.I64))) :
    combine lh rh = (do let i ← imax lh rh; i + 1#i64 : Result Std.I64) := by
  rw [combine, if_neg h1, if_neg h2, hd, Std.pure_bind, ha, Std.pure_bind, if_neg h3]

open Aegis.IsBalanced in
/-- The positive branch yields `ok m` with `m = max lh rh + 1`. -/
theorem combine_pos_value (lh rh diff adiff : Std.I64)
    (hd : lh - rh = ok diff) (ha : iabs diff = ok adiff)
    (h1 : ¬ lh < (0#i64 : Std.I64)) (h2 : ¬ rh < (0#i64 : Std.I64))
    (h3 : ¬ (adiff > (1#i64 : Std.I64)))
    (hlb : (lh : ℤ) ≤ 2 ^ 63 - 2) (hrb : (rh : ℤ) ≤ 2 ^ 63 - 2) :
    ∃ m : Std.I64, combine lh rh = ok m ∧ (m : ℤ) = max (lh : ℤ) (rh : ℤ) + 1 := by
  have hcp := combine_pos lh rh diff adiff hd ha h1 h2 h3
  -- compute the do-block via imax_eq
  rw [imax_eq, Std.pure_bind] at hcp
  set b : Std.I64 := if rh > lh then rh else lh with hb
  -- the result value b + 1#i64, via add_eq_ok
  have hlh0 : (0:ℤ) ≤ (lh : ℤ) := by
    have h : (0#i64 : Std.I64) ≤ lh := not_lt.mp h1
    have := le_iff (0#i64) lh |>.mp h; simpa using this
  have hrh0 : (0:ℤ) ≤ (rh : ℤ) := by
    have h : (0#i64 : Std.I64) ≤ rh := not_lt.mp h2
    have := le_iff (0#i64) rh |>.mp h; simpa using this
  have hbval : (b : ℤ) = max (lh : ℤ) (rh : ℤ) := by
    by_cases hgt : lh < rh
    · rw [hb, if_pos (gt_iff_lt.mpr hgt)]
      have hge : (lh : ℤ) ≤ (rh : ℤ) := by rw [← le_iff]; exact le_of_lt hgt
      rw [max_eq_right hge]
    · rw [hb, if_neg hgt]
      have hlr : rh ≤ lh := not_lt.mp hgt
      have hge : (rh : ℤ) ≤ (lh : ℤ) := by rw [← le_iff]; exact hlr
      rw [max_eq_left hge]
  have hb0 : (0:ℤ) ≤ (b:ℤ) := by rw [hbval]; omega
  have hbub : (b : ℤ) ≤ 2 ^ 63 - 2 := by rw [hbval]; omega
  clear_value b
  obtain ⟨m, hm, hmval⟩ := add_eq_ok b (1#i64)
    (by rw [coe_one]; omega)
    (by rw [coe_one]; omega)
  refine ⟨m, ?_, ?_⟩
  · rw [hcp, hm]
  · rw [hmval, hbval, coe_one]

open Aegis.IsBalanced in
/-- When the absolute difference exceeds one, `combine` returns `-1`, even if
both heights are nonnegative. -/
theorem combine_pos_overflow (lh rh diff adiff : Std.I64)
    (hd : lh - rh = ok diff) (ha : iabs diff = ok adiff)
    (h1 : ¬ lh < (0#i64 : Std.I64)) (h2 : ¬ rh < (0#i64 : Std.I64))
    (h3 : adiff > (1#i64 : Std.I64)) :
    combine lh rh = ok ((-1 : ℤ)#i64) := by
  rw [combine, if_neg h1, if_neg h2, hd, Std.pure_bind, ha, Std.pure_bind,
    if_pos h3]

end AegisSpec.IsBalancedHelper

end -- Aegis.IsBalancedSpec

/-!
# Specifications of `Aegis.IsBalanced.is_balanced`

LeetCode problem `balanced-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result



namespace AegisSpec.IsBalanced

open Aegis.IsBalanced (Tree)
open AegisSpec.IsBalancedHelper

def size : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => size l + size r + 1

def h : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (h l) (h r)

def hdist (l r : Tree) : Nat := Int.natAbs ((h l : Int) - (h r : Int))

def B : Tree → Bool
  | Tree.Null => true
  | Tree.Node _ l r => B l && B r && decide (hdist l r ≤ 1)

def AllValues (P : Int → Prop) : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => P v.val ∧ AllValues P l ∧ AllValues P r

def ValuesInBounds (t : Tree) : Prop :=
  AllValues (fun v => -10000 ≤ v ∧ v ≤ 10000) t

def SubtreeOcc (s : Tree) : Tree → Prop
  | Tree.Null => s = Tree.Null
  | Tree.Node v l r => s = Tree.Node v l r ∨ SubtreeOcc s l ∨ SubtreeOcc s r

def SameShape : Tree → Tree → Prop
  | Tree.Null, Tree.Null => True
  | Tree.Node _ l₁ r₁, Tree.Node _ l₂ r₂ => SameShape l₁ l₂ ∧ SameShape r₁ r₂
  | _, _ => False

/-- The `Nat` height is bounded by the number of nodes. -/
theorem h_le_size (t : Tree) : h t ≤ size t := by
  induction t with
  | Null => simp [h, size]
  | Node v l r ihl ihr =>
    simp only [h, size]
    omega

open Aegis.IsBalanced in
/-- Characterization of `height`: it always succeeds, returning a nonnegative
value (equal to the `Nat` height `h`) when the subtree is balanced (`B t = true`)
and `-1` otherwise. -/
theorem height_eq (t : Tree) (htb : h t ≤ 5000) :
    (B t = true ∧ ∃ n : IScalar IScalarTy.I64, height t = ok n ∧ (0#i64 : IScalar IScalarTy.I64) ≤ n ∧ (n : ℤ) = (h t : ℤ)) ∨
    (B t = false ∧ height t = ok ((-1 : ℤ)#i64)) := by
  induction t with
  | Null =>
    left
    refine ⟨rfl, (0#i64 : IScalar IScalarTy.I64), ?_, le_refl _, ?_⟩
    · simp [height]
    · simp [h, coe_zero]
  | Node v l r ihl ihr =>
    have htlb : h l ≤ 5000 := by
      have hsub : size l ≤ size (Tree.Node v l r) := by simp [size]; omega
      have : h (Tree.Node v l r) = 1 + max (h l) (h r) := rfl
      omega
    have htub : h r ≤ 5000 := by
      have hsub : size r ≤ size (Tree.Node v l r) := by simp [size]; omega
      have : h (Tree.Node v l r) = 1 + max (h l) (h r) := rfl
      omega
    have ihl' := ihl htlb
    have ihr' := ihr htub
    rcases ihl' with ⟨hlB, vl, hvl, hvlt, hvlt'⟩ | hl
    · rcases ihr' with ⟨hrB, vr, hvr, hvrt, hvrt'⟩ | hr
      · -- both balanced
        by_cases hd1 : hdist l r ≤ 1
        · -- balanced: heights differ by at most 1
          left
          have hb : B (Tree.Node v l r) = true := by
            show B l && B r && decide (hdist l r ≤ 1) = true
            rw [hlB, hrB]
            simp [hd1]
          have hvl0 : ¬ (vl < (0#i64 : Std.I64)) := by
            rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_zero]
            have hh := (AegisSpec.IsBalancedHelper.le_iff (0#i64) vl).mp hvlt
            rw [AegisSpec.IsBalancedHelper.coe_zero] at hh; omega
          have hr0 : ¬ (vr < (0#i64 : Std.I64)) := by
            rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_zero]
            have hh := (AegisSpec.IsBalancedHelper.le_iff (0#i64) vr).mp hvrt
            rw [AegisSpec.IsBalancedHelper.coe_zero] at hh; omega
          -- bounds: the scalar heights are small
          have hvlb : (vl : ℤ) ≤ 2 ^ 63 - 2 := by
            rw [hvlt']; omega
          have hrvb : (vr : ℤ) ≤ 2 ^ 63 - 2 := by
            rw [hvrt']; omega
          -- bounds on vl, vr as integers
          have hvln : (0:ℤ) ≤ (vl:ℤ) := by rw [hvlt']; positivity
          have hvrn : (0:ℤ) ≤ (vr:ℤ) := by rw [hvrt']; positivity
          -- extract diff from the scalar subtraction vl - vr, with its value
          obtain ⟨diff, hdiffv, hdiffcoe⟩ :=
            AegisSpec.IsBalancedHelper.sub_eq_ok vl vr
              (by omega) (by omega)
          -- relate diff to the Nat heights
          have hdiffval : (diff : ℤ) = (h l : ℤ) - (h r : ℤ) := by
            rw [hdiffcoe, hvlt', hvrt']
          -- bounds on diff
          have hdlo : -2 ^ 63 < (diff : ℤ) := by rw [hdiffval]; omega
          have hdhi : (diff : ℤ) < 2 ^ 63 := by rw [hdiffval]; omega
          -- compute the absolute difference
          obtain ⟨adiff, hadiffv, hadiffval⟩ :=
            AegisSpec.IsBalancedHelper.iabs_eq_ok diff hdlo hdhi
          have hadiffn : (adiff : ℤ) = (hdist l r : ℤ) := by
            rw [hadiffval, hdiffval]
            rfl
          -- the absolute-difference condition
          have h3 : ¬ (adiff > (1#i64 : Std.I64)) := by
            intro hgt
            have hgt' : ((1#i64 : Std.I64) : ℤ) < (adiff : ℤ) :=
              (AegisSpec.IsBalancedHelper.lt_iff (1#i64) adiff).mp hgt
            rw [AegisSpec.IsBalancedHelper.coe_one, hadiffn] at hgt'
            have hd1' : (hdist l r : ℤ) ≤ 1 := by exact_mod_cast hd1
            omega
          obtain ⟨m, hm, hmval⟩ :=
            AegisSpec.IsBalancedHelper.combine_pos_value vl vr diff adiff
              hdiffv hadiffv hvl0 hr0 h3 hvlb hrvb
          refine ⟨hb, m, ?_, ?_, ?_⟩
          · rw [AegisSpec.IsBalancedHelper.height_node hvl hvr, hm]
          · rw [AegisSpec.IsBalancedHelper.le_iff]
            have hvln : (0:ℤ) ≤ (vl : ℤ) := by rw [hvlt']; positivity
            have hvrn : (0:ℤ) ≤ (vr : ℤ) := by rw [hvrt']; positivity
            show (0:ℤ) ≤ (m : ℤ)
            rw [hmval]
            have : (0:ℤ) ≤ max (vl : ℤ) (vr : ℤ) := le_max_of_le_left hvln
            omega
          · rw [hmval, hvlt', hvrt']
            show (max (h l : ℤ) (h r : ℤ) + 1) = ((h (Tree.Node v l r) : ℤ))
            rw [show h (Tree.Node v l r) = 1 + max (h l) (h r) from rfl]
            push_cast
            ring
        · -- unbalanced: height difference exceeds 1
          right
          have hbfalse : B (Tree.Node v l r) = false := by
            show (B l && B r && decide (hdist l r ≤ 1)) = false
            rw [hlB, hrB]
            simp [hd1]
          refine ⟨hbfalse, ?_⟩
          show height (Tree.Node v l r) = ok ((-1 : ℤ)#i64)
          have hvl0 : ¬ (vl < (0#i64 : Std.I64)) := by
            rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_zero]
            have hh := (AegisSpec.IsBalancedHelper.le_iff (0#i64) vl).mp hvlt
            rw [AegisSpec.IsBalancedHelper.coe_zero] at hh; omega
          have hr0 : ¬ (vr < (0#i64 : Std.I64)) := by
            rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_zero]
            have hh := (AegisSpec.IsBalancedHelper.le_iff (0#i64) vr).mp hvrt
            rw [AegisSpec.IsBalancedHelper.coe_zero] at hh; omega
          obtain ⟨diff, hdiffv, hdiffcoe⟩ :=
            AegisSpec.IsBalancedHelper.sub_eq_ok vl vr
              (by omega) (by omega)
          have hdiffval : (diff : ℤ) = (h l : ℤ) - (h r : ℤ) := by
            rw [hdiffcoe, hvlt', hvrt']
          have hdlo : -2 ^ 63 < (diff : ℤ) := by rw [hdiffval]; omega
          have hdhi : (diff : ℤ) < 2 ^ 63 := by rw [hdiffval]; omega
          obtain ⟨adiff, hadiffv, hadiffval⟩ :=
            AegisSpec.IsBalancedHelper.iabs_eq_ok diff hdlo hdhi
          have hadiffn : (adiff : ℤ) = (hdist l r : ℤ) := by
            rw [hadiffval, hdiffval]
            rfl
          have h3 : (adiff > (1#i64 : Std.I64)) := by
            rw [AegisSpec.IsBalancedHelper.lt_iff] at *
            have hgt : ((1#i64 : Std.I64) : ℤ) < (adiff : ℤ) := by
              rw [hadiffn]
              have : (1:ℤ) < (hdist l r : ℤ) := by exact_mod_cast Nat.lt_of_not_le hd1
              simpa using this
            simpa using hgt
          rw [AegisSpec.IsBalancedHelper.height_node hvl hvr]
          exact AegisSpec.IsBalancedHelper.combine_pos_overflow vl vr diff adiff
            hdiffv hadiffv hvl0 hr0 h3
      · -- l balanced, r not
        right
        refine ⟨by simp [B, hlB, hr], ?_⟩
        show height (Tree.Node v l r) = ok ((-1 : ℤ)#i64)
        have hvl0 : ¬ (vl < (0#i64 : Std.I64)) := by
          rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_zero]
          have hh := (AegisSpec.IsBalancedHelper.le_iff (0#i64) vl).mp hvlt
          rw [AegisSpec.IsBalancedHelper.coe_zero] at hh; omega
        rw [AegisSpec.IsBalancedHelper.height_node hvl hr.2]
        apply AegisSpec.IsBalancedHelper.combine_neg_rhs vl ((-1 : ℤ)#i64) hvl0
        rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_neg_one,
          AegisSpec.IsBalancedHelper.coe_zero]
        norm_num
    · rcases ihr' with ⟨hrB, vr, hvr, hvrt, hvrt'⟩ | hr
      · -- l not balanced, r balanced
        right
        refine ⟨by simp [B, hl, hrB], ?_⟩
        show height (Tree.Node v l r) = ok ((-1 : ℤ)#i64)
        rw [AegisSpec.IsBalancedHelper.height_node hl.2 hvr]
        apply AegisSpec.IsBalancedHelper.combine_neg_lhs ((-1 : ℤ)#i64) vr
        rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_neg_one,
          AegisSpec.IsBalancedHelper.coe_zero]
        norm_num
      · -- neither balanced
        right
        refine ⟨by simp [B, hl, hr], ?_⟩
        show height (Tree.Node v l r) = ok ((-1 : ℤ)#i64)
        rw [AegisSpec.IsBalancedHelper.height_node hl.2 hr.2]
        apply AegisSpec.IsBalancedHelper.combine_neg_lhs ((-1 : ℤ)#i64) ((-1 : ℤ)#i64)
        rw [AegisSpec.IsBalancedHelper.lt_iff, AegisSpec.IsBalancedHelper.coe_neg_one,
          AegisSpec.IsBalancedHelper.coe_zero]
        norm_num

open Aegis.IsBalanced in
theorem spec_1 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root) :
    ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res ∧ (res = true ↔ B root = true) := by
  rcases height_eq root (by have := h_le_size root; omega) with
      ⟨hB, n, hn, hnn, _⟩ | ⟨hB, hn⟩
  · -- balanced case
    refine ⟨decide (n >= (0#i64 : Std.I64)), ?_, ?_⟩
    · show Aegis.IsBalanced.is_balanced root = ok (decide (n >= (0#i64 : Std.I64)))
      unfold Aegis.IsBalanced.is_balanced
      rw [hn, Std.pure_bind]
    · rw [hB]
      simp only [decide_eq_true_eq, iff_true]
      exact hnn
  · -- unbalanced case
    refine ⟨decide (((-1 : ℤ)#i64 : Std.I64) >= (0#i64 : Std.I64)), ?_, ?_⟩
    · show Aegis.IsBalanced.is_balanced root
        = ok (decide (((-1 : ℤ)#i64 : Std.I64) >= (0#i64 : Std.I64)))
      unfold Aegis.IsBalanced.is_balanced
      rw [hn, Std.pure_bind]
    · rw [hB]
      rw [decide_eq_true_eq, ge_iff_le, AegisSpec.IsBalancedHelper.le_iff,
        AegisSpec.IsBalancedHelper.coe_zero, AegisSpec.IsBalancedHelper.coe_neg_one]
      simp

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root), ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res ∧ (res = true ↔ B root = true)) := by
  sorry

/-- is_balanced(root) returns a result, either true or false; it does not fail.
  Preconditions: root is any finite Tree with at most 5000 nodes; node values may be arbitrary i64 values. -/
theorem spec_2 (root : Tree) (hsize : size root ≤ 5000) :
    ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000), ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res) := by
  sorry

/-- Whenever is_balanced(root) returns a result res with res=true, for every subtree occurrence s of root that is of the form Node(v, l, r), the heights of l and r differ by at most 1, i.e. |h(l)-h(r)| <= 1. Here h(Null)=0, h(Node(_,a,b))=1+max(h(a),h(b)), and a subtree occurrence means any tree obtained by following zero or more left or right child pointers from root, with root itself included.
  Preconditions: root is any Tree satisfying the problem constraints: the number of nodes in root is at most 5000 and all node values are in [-10000,10000]. -/
theorem spec_3 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok true) :
    ∀ s : Tree, SubtreeOcc s root → ∀ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r → hdist l r ≤ 1 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok true), ∀ s : Tree, SubtreeOcc s root → ∀ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r → hdist l r ≤ 1) := by
  sorry

/-- Whenever is_balanced(root) returns a result res with res=false, there exists a subtree occurrence s of root of the form Node(v, l, r) such that |h(l)-h(r)| > 1, where h(Null)=0, h(Node(_,a,b))=1+max(h(a),h(b)), and a subtree occurrence means any tree obtained by following zero or more left or right child pointers from root, with root itself included.
  Preconditions: root is any Tree satisfying the problem constraints: the number of nodes in root is at most 5000 and all node values are in [-10000,10000]. -/
theorem spec_4 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok false) :
    ∃ s : Tree, SubtreeOcc s root ∧ ∃ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r ∧ 1 < hdist l r := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok false), ∃ s : Tree, SubtreeOcc s root ∧ ∃ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r ∧ 1 < hdist l r) := by
  sorry

/-- Whenever is_balanced(root1) returns a result res1 and is_balanced(root2) returns a result res2, res1 = res2.
  Preconditions: root1 and root2 are Trees with the same shape, meaning they have Null at exactly the same positions and Node at exactly the same positions, while stored i64 values may differ; each has at most 5000 nodes. -/
theorem spec_5 (root1 root2 : Tree) (hshape : SameShape root1 root2)
    (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
    (res1 res2 : Bool)
    (hres1 : Aegis.IsBalanced.is_balanced root1 = ok res1)
    (hres2 : Aegis.IsBalanced.is_balanced root2 = ok res2) :
    res1 = res2 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root1 root2 : Tree) (hshape : SameShape root1 root2)
    (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
    (res1 res2 : Bool)
    (hres1 : Aegis.IsBalanced.is_balanced root1 = ok res1)
    (hres2 : Aegis.IsBalanced.is_balanced root2 = ok res2), res1 = res2) := by
  sorry

end AegisSpec.IsBalanced
