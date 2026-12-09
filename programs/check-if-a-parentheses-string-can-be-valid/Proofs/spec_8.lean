import Aegis.CanBeValid.Code.Funs

/-
Proof of `spec_8` (check-if-a-parentheses-string-can-be-valid).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CanBeValid.Congr

/-!
# Congruence lemmas for `can_be_valid`

These lemmas show that the internal loops of `can_be_valid` depend on the string
`s` only at positions where `locked` marks a character as `'1'`.  Consequently,
two strings agreeing on those positions produce the same result.
-/

open Aeneas Aeneas.Std Result Aegis.CanBeValid

namespace AegisSpec.CanBeValid

theorem index_usize_eq (s : Slice Std.U8) (i : Std.Usize) (h : (i:Nat) < s.val.length) :
    s.index_usize i = ok (s.val[(i:Nat)]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hval : s[i]? = some (s.val[(i:Nat)]) := by
    rw [show s[i]? = s.val[(i:Nat)]? from rfl]
    exact List.getElem?_eq_getElem h
  rw [hval]

/-- One-step body equality for loop 0. -/
theorem body0_eq (s1 s2 locked : Slice Std.U8) (n nl : Std.Usize)
    (ok1 : Bool) (balance : Std.I64) (i : Std.Usize)
    (hnl : (nl:Nat) = locked.val.length)
    (hl1 : (s1.val.length : Nat) = locked.val.length)
    (hl2 : (s2.val.length : Nat) = locked.val.length)
    (Agr : ∀ j, j < locked.val.length → locked.val[j]? = some (49#u8) →
      s1.val[j]? = s2.val[j]?) :
    can_be_valid_loop0.body s1 locked n nl ok1 balance i =
      can_be_valid_loop0.body s2 locked n nl ok1 balance i := by
  rw [can_be_valid_loop0.body.eq_1, can_be_valid_loop0.body.eq_1]
  by_cases hi_n : i < n
  · rw [if_pos hi_n, if_pos hi_n]
    by_cases h_inl : i < nl
    · rw [if_pos h_inl, if_pos h_inl]
      have hi_nl : (i:Nat) < nl := by exact_mod_cast h_inl
      have hi_len : (i:Nat) < locked.val.length := by rw [← hnl]; exact hi_nl
      have hi_len1 : (i:Nat) < s1.val.length := by rw [hl1]; exact hi_len
      have hi_len2 : (i:Nat) < s2.val.length := by rw [hl2]; exact hi_len
      rw [index_usize_eq locked i hi_len, index_usize_eq s1 i hi_len1,
          index_usize_eq s2 i hi_len2]
      have e1 : ((do let i1 ← ok (locked.val[(i:Nat)]); if i1 = 49#u8 then (do let i2 ← ok (s1.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false) else ok false)) = (if locked.val[(i:Nat)] = 49#u8 then (do let i2 ← ok (s1.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false) else ok false) := bind_tc_ok _ _
      have e2 : ((do let i1 ← ok (locked.val[(i:Nat)]); if i1 = 49#u8 then (do let i2 ← ok (s2.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false) else ok false)) = (if locked.val[(i:Nat)] = 49#u8 then (do let i2 ← ok (s2.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false) else ok false) := bind_tc_ok _ _
      rw [e1, e2]
      by_cases h49 : locked.val[(i:Nat)] = 49#u8
      · rw [if_pos h49, if_pos h49]
        have ei1 : ((do let i2 ← ok (s1.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false)) = (if s1.val[(i:Nat)] = 41#u8 then ok true else ok false) := bind_tc_ok _ _
        have ei2 : ((do let i2 ← ok (s2.val[(i:Nat)]); if i2 = 41#u8 then ok true else ok false)) = (if s2.val[(i:Nat)] = 41#u8 then ok true else ok false) := bind_tc_ok _ _
        rw [ei1, ei2]
        have hlval : locked.val[(i:Nat)]? = some (49#u8) := by
          rw [List.getElem?_eq_getElem hi_len, h49]
        have hAg : s1.val[(i:Nat)]? = s2.val[(i:Nat)]? := Agr (i:Nat) hi_len hlval
        have hvaleq : s1.val[(i:Nat)] = s2.val[(i:Nat)] := by
          rw [List.getElem?_eq_getElem hi_len1, List.getElem?_eq_getElem hi_len2] at hAg
          exact Option.some.inj hAg
        rw [hvaleq]
      · rw [if_neg h49, if_neg h49]
    · rw [if_neg h_inl, if_neg h_inl]
  · rw [if_neg hi_n, if_neg hi_n]

/-- Loop 0 equality: both runs agree whenever they agree on locked positions. -/
theorem loop0_eq (s1 s2 locked : Slice Std.U8) (n nl : Std.Usize)
    (hnl : (nl:Nat) = locked.val.length)
    (hl1 : (s1.val.length : Nat) = locked.val.length)
    (hl2 : (s2.val.length : Nat) = locked.val.length)
    (Agr : ∀ j, j < locked.val.length → locked.val[j]? = some (49#u8) →
      s1.val[j]? = s2.val[j]?) :
    ∀ m (ok1 : Bool) (balance : Std.I64) (i : Std.Usize),
      (i:Nat) + m = (n:Nat) →
      can_be_valid_loop0 s1 locked n nl ok1 balance i =
        can_be_valid_loop0 s2 locked n nl ok1 balance i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro ok1 balance i hi
    have hfun : (fun x : Bool × Std.I64 × Std.Usize =>
          can_be_valid_loop0.body s1 locked n nl x.1 x.2.1 x.2.2) =
        (fun x : Bool × Std.I64 × Std.Usize =>
          can_be_valid_loop0.body s2 locked n nl x.1 x.2.1 x.2.2) := by
      funext x
      obtain ⟨ok2, balance1, i1⟩ := x
      exact body0_eq s1 s2 locked n nl ok2 balance1 i1 hnl hl1 hl2 Agr
    unfold can_be_valid_loop0
    rw [Aeneas.Std.loop.eq_1, Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hfun,
        body0_eq s1 s2 locked n nl ok1 balance i hnl hl1 hl2 Agr]

/-- One-step body equality for loop 1. -/
theorem body1_eq (s1 s2 locked : Slice Std.U8) (nl : Std.Usize)
    (ok1 : Bool) (balance : Std.I64) (i : Std.Usize)
    (hnl : (nl:Nat) = locked.val.length)
    (hl1 : (s1.val.length : Nat) = locked.val.length)
    (hl2 : (s2.val.length : Nat) = locked.val.length)
    (Agr : ∀ j, j < locked.val.length → locked.val[j]? = some (49#u8) →
      s1.val[j]? = s2.val[j]?) :
    can_be_valid_loop1.body s1 locked nl ok1 balance i =
      can_be_valid_loop1.body s2 locked nl ok1 balance i := by
  rw [can_be_valid_loop1.body.eq_1, can_be_valid_loop1.body.eq_1]
  by_cases hi_n : (0#usize : Std.Usize) < i
  · rw [if_pos hi_n, if_pos hi_n]
    refine bind_congr
      (x := i - 1#usize)
      (fun j => ?_)
    by_cases h_inl : j < nl
    · rw [if_pos h_inl, if_pos h_inl]
      have hj_nl : (j:Nat) < nl := by exact_mod_cast h_inl
      have hj_len : (j:Nat) < locked.val.length := by rw [← hnl]; exact hj_nl
      have hj_len1 : (j:Nat) < s1.val.length := by rw [hl1]; exact hj_len
      have hj_len2 : (j:Nat) < s2.val.length := by rw [hl2]; exact hj_len
      rw [index_usize_eq locked j hj_len, index_usize_eq s1 j hj_len1,
          index_usize_eq s2 j hj_len2]
      have e1 : ((do let i2 ← ok (locked.val[(j:Nat)]); if i2 = 49#u8 then (do let i3 ← ok (s1.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false) else ok false)) = (if locked.val[(j:Nat)] = 49#u8 then (do let i3 ← ok (s1.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false) else ok false) := bind_tc_ok _ _
      have e2 : ((do let i2 ← ok (locked.val[(j:Nat)]); if i2 = 49#u8 then (do let i3 ← ok (s2.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false) else ok false)) = (if locked.val[(j:Nat)] = 49#u8 then (do let i3 ← ok (s2.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false) else ok false) := bind_tc_ok _ _
      rw [e1, e2]
      by_cases h49 : locked.val[(j:Nat)] = 49#u8
      · rw [if_pos h49, if_pos h49]
        have ei1 : ((do let i3 ← ok (s1.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false)) = (if s1.val[(j:Nat)] = 40#u8 then ok true else ok false) := bind_tc_ok _ _
        have ei2 : ((do let i3 ← ok (s2.val[(j:Nat)]); if i3 = 40#u8 then ok true else ok false)) = (if s2.val[(j:Nat)] = 40#u8 then ok true else ok false) := bind_tc_ok _ _
        rw [ei1, ei2]
        have hlval : locked.val[(j:Nat)]? = some (49#u8) := by
          rw [List.getElem?_eq_getElem hj_len, h49]
        have hAg : s1.val[(j:Nat)]? = s2.val[(j:Nat)]? := Agr (j:Nat) hj_len hlval
        have hvaleq : s1.val[(j:Nat)] = s2.val[(j:Nat)] := by
          rw [List.getElem?_eq_getElem hj_len1, List.getElem?_eq_getElem hj_len2] at hAg
          exact Option.some.inj hAg
        rw [hvaleq]
      · rw [if_neg h49, if_neg h49]
    · rw [if_neg h_inl, if_neg h_inl]
  · rw [if_neg hi_n, if_neg hi_n]

/-- Loop 1 equality. -/
theorem loop1_eq (s1 s2 locked : Slice Std.U8) (nl : Std.Usize)
    (hnl : (nl:Nat) = locked.val.length)
    (hl1 : (s1.val.length : Nat) = locked.val.length)
    (hl2 : (s2.val.length : Nat) = locked.val.length)
    (Agr : ∀ j, j < locked.val.length → locked.val[j]? = some (49#u8) →
      s1.val[j]? = s2.val[j]?) :
    ∀ m (ok1 : Bool) (balance : Std.I64) (i : Std.Usize),
      (i:Nat) = m →
      can_be_valid_loop1 s1 locked nl ok1 balance i =
        can_be_valid_loop1 s2 locked nl ok1 balance i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro ok1 balance i hi
    have hfun : (fun x : Bool × Std.I64 × Std.Usize =>
          can_be_valid_loop1.body s1 locked nl x.1 x.2.1 x.2.2) =
        (fun x : Bool × Std.I64 × Std.Usize =>
          can_be_valid_loop1.body s2 locked nl x.1 x.2.1 x.2.2) := by
      funext x
      obtain ⟨ok2, balance1, i1⟩ := x
      exact body1_eq s1 s2 locked nl ok2 balance1 i1 hnl hl1 hl2 Agr
    unfold can_be_valid_loop1
    rw [Aeneas.Std.loop.eq_1, Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hfun, body1_eq s1 s2 locked nl ok1 balance i hnl hl1 hl2 Agr]

end AegisSpec.CanBeValid

end -- Aegis.CanBeValid.Congr

section -- inlined from Aegis.CanBeValid.ResultInj

/-!
# Injectivity of the coinductive `Result` constructors

The `Result` type used by `can_be_valid` is the Aeneas coinductive tree
`Aeneas.Std.Result = ITree RustEffect Bool`.  This file records the fact that
its "success" constructor `ok` (= `ITree.ret`) is injective, which is needed to
extract equality of the underlying booleans from an equality of computations.
-/

open Aeneas Aeneas.Std Result Data.Coinductive

namespace Aegis.CanBeValid

/-- Injectivity of `ITreeF.ret`. -/
theorem itreeF_ret_inj.{u, v} {E : Effect} {R : Type v} {ITree : Type (max u v)}
    {r1 r2 : R} (h : (@ITreeF.ret E R ITree r1) = (@ITreeF.ret E R ITree r2)) : r1 = r2 := by
  injection h

/-- `PF.map` over `ITreeF.ret` leaves the value untouched. -/
theorem pf_map_ret.{u} {E : Effect} {R : Type u}
    (g : ITree E R → T) (r : R) :
    PF.map (ITreeF E R) g (ITreeF.ret r) = ITreeF.ret r := rfl

/-- Injectivity of `ITree.ret`. -/
theorem itree_ret_inj.{u} {E : Effect} {R : Type u}
    {r1 r2 : R} (h : (@ITree.ret E R r1) = (@ITree.ret E R r2)) : r1 = r2 := by
  unfold ITree.ret at h
  have hfun : (ITree.fold (ITreeF.ret r1) : CoInd (ITreeF E R)).approx =
      (ITree.fold (ITreeF.ret r2) : CoInd (ITreeF E R)).approx := by
    exact congrArg CoInd.approx h
  -- hfun : equality of the `approx` functions; evaluate at `1 = Nat.succ 0`
  have h1 : PF.map (ITreeF E R) (fun c : ITree E R => c.approx 0) (ITreeF.ret r1) =
      PF.map (ITreeF E R) (fun c : ITree E R => c.approx 0) (ITreeF.ret r2) :=
    congrFun hfun 1
  rw [pf_map_ret, pf_map_ret] at h1
  exact itreeF_ret_inj h1

/-- Injectivity of `ok` for the coinductive `Result`. -/
theorem ok_ret_inj {r1 r2 : Bool}
    (h : (@Aeneas.Std.Result.ok Bool r1) = (@Aeneas.Std.Result.ok Bool r2)) : r1 = r2 := by
  unfold Aeneas.Std.Result.ok Aeneas.Std.Result at h
  exact itree_ret_inj (E := RustEffect) (R := Bool) h

end Aegis.CanBeValid

end -- Aegis.CanBeValid.ResultInj

/-!
# Specifications of `Aegis.CanBeValid.can_be_valid`

LeetCode problem `check-if-a-parentheses-string-can-be-valid`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
  open Aegis.CanBeValid

  namespace AegisSpec.CanBeValid

  def cLParen : Nat := 40

  def cRParen : Nat := 41

  def cZero : Nat := 48

  def cOne : Nat := 49

  def IsLParen (c : Std.U8) : Prop := c.val = cLParen

  def IsRParen (c : Std.U8) : Prop := c.val = cRParen

  def IsParen (c : Std.U8) : Prop := IsLParen c ∨ IsRParen c

  def len (s : Slice Std.U8) : Nat := s.val.length

  def byteAt (l : List Std.U8) (i : Nat) : Option Nat := (l[i]?).map fun c => c.val

  def sliceAt (s : Slice Std.U8) (i : Nat) : Option Nat := byteAt s.val i

  def countUpTo (l : List Std.U8) (b : Nat) (k : Nat) : Nat :=
    (l.take k).countP fun c => c.val == b

  def openUpTo (l : List Std.U8) (k : Nat) : Nat := countUpTo l cLParen k

  def closeUpTo (l : List Std.U8) (k : Nat) : Nat := countUpTo l cRParen k

  def IsBalanced (l : List Std.U8) : Prop :=
    (∀ k, k ≤ l.length → closeUpTo l k ≤ openUpTo l k) ∧
      openUpTo l l.length = closeUpTo l l.length

  def lockedCountUpTo (s locked : Slice Std.U8) (b : Nat) (k : Nat) : Nat :=
    ((s.val.zip locked.val).take k).countP fun p => p.2.val == cOne && p.1.val == b

  def lockedCountFrom (s locked : Slice Std.U8) (b : Nat) (k : Nat) : Nat :=
    ((s.val.zip locked.val).drop k).countP fun p => p.2.val == cOne && p.1.val == b

  def swapParen (c : Std.U8) : Std.U8 := if c.val == cRParen then 40#u8 else 41#u8

  def mirrorList (l : List Std.U8) : List Std.U8 := l.reverse.map swapParen

  def mirrorSlice (s : Slice Std.U8) : Slice Std.U8 :=
    Slice.from (mirrorList s.val) (by
      rw [mirrorList, List.length_map, List.length_reverse]
      rw [show s.val.length = s.leng from Aeneas.Data.ListN.ListN_length s.list]
      exact Slice.bound s)

  def reverseSlice (locked : Slice Std.U8) : Slice Std.U8 :=
    Slice.from locked.val.reverse (by
      rw [List.length_reverse]
      rw [show locked.val.length = locked.leng from Aeneas.Data.ListN.ListN_length locked.list]
      exact Slice.bound locked)

  /-- Whenever can_be_valid(s, locked) returns a result r, r = true if and only if there exists a sequence t of length len(s) such that: (1) every entry of t is '(' or ')'; (2) for every i with 0 <= i < len(s), if locked[i] = '1' then t[i] = s[i]; (3) t is a balanced parentheses string, i.e., for every k with 0 <= k <= len(s) the number of indices i with 0 <= i < k and t[i] = '(' is at least the number of indices i with 0 <= i < k and t[i] = ')', and the total number of '(' in t equals the total number of ')' in t.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_1 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      (r = true ↔
        ∃ t : List Std.U8,
          t.length = len s ∧
            (∀ c, c ∈ t → IsParen c) ∧
              (∀ i, i < len s → sliceAt locked i = some cOne → byteAt t i = sliceAt s i) ∧
                IsBalanced t) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), (r = true ↔
          ∃ t : List Std.U8,
            t.length = len s ∧
              (∀ c, c ∈ t → IsParen c) ∧
                (∀ i, i < len s → sliceAt locked i = some cOne → byteAt t i = sliceAt s i) ∧
                  IsBalanced t)) := by
    sorry

  /-- For every s and locked satisfying the preconditions, can_be_valid(s, locked) returns a result r (it does not fail).
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_2 (s locked : Slice Std.U8)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne) :
      ∃ r : Bool, can_be_valid s locked = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (s locked : Slice Std.U8)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne), ∃ r : Bool, can_be_valid s locked = ok r) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if r = true then len(s) is even.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_3 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      r = true → Even (len s) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), r = true → Even (len s)) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if r = true then 2 * A <= len(s) and 2 * B <= len(s), where A is the number of indices i with 0 <= i < len(s), locked[i] = '1', and s[i] = '(', and B is the number of indices i with 0 <= i < len(s), locked[i] = '1', and s[i] = ')'.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_4 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      r = true →
        2 * lockedCountUpTo s locked cLParen (len s) ≤ len s ∧
          2 * lockedCountUpTo s locked cRParen (len s) ≤ len s := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), r = true →
          2 * lockedCountUpTo s locked cLParen (len s) ≤ len s ∧
            2 * lockedCountUpTo s locked cRParen (len s) ≤ len s) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if s is a balanced parentheses string (for every k with 0 <= k <= len(s) the prefix s[0..k) has at least as many '(' as ')', and the total numbers of '(' and ')' in s are equal), then r = true.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_5 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      IsBalanced s.val → r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), IsBalanced s.val → r = true) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if locked[i] = '1' for every i with 0 <= i < len(s), then r = true if and only if s is a balanced parentheses string (for every k with 0 <= k <= len(s) the prefix s[0..k) has at least as many '(' as ')', and the total numbers of '(' and ')' in s are equal).
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_6 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r)
      (hall : ∀ i, i < len s → sliceAt locked i = some cOne) :
      (r = true ↔ IsBalanced s.val) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r)
        (hall : ∀ i, i < len s → sliceAt locked i = some cOne), (r = true ↔ IsBalanced s.val)) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if locked[i] = '0' for every i with 0 <= i < len(s), then r = true if and only if len(s) is even.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_7 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r)
      (hnone : ∀ i, i < len s → sliceAt locked i = some cZero) :
      (r = true ↔ Even (len s)) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r)
        (hnone : ∀ i, i < len s → sliceAt locked i = some cZero), (r = true ↔ Even (len s))) := by
    sorry

  /-- For any s1, s2, and locked of common length satisfying the preconditions, if s1[i] = s2[i] for every i with 0 <= i < len(locked) and locked[i] = '1', then for any results r1 and r2 returned by can_be_valid(s1, locked) and can_be_valid(s2, locked) respectively, r1 = r2.
    Preconditions: len(s1) = len(s2) = len(locked); len(locked) >= 1; for every i with 0 <= i < len(locked), s1[i] and s2[i] are '(' or ')', and locked[i] is '0' or '1'. -/
  theorem spec_8 (s1 s2 locked : Slice Std.U8) (r1 r2 : Bool)
      (h1 : len s1 = len locked)
      (h2 : len s2 = len locked)
      (hne : 1 ≤ len locked)
      (hs1 : ∀ i, i < len locked →
        sliceAt s1 i = some cLParen ∨ sliceAt s1 i = some cRParen)
      (hs2 : ∀ i, i < len locked →
        sliceAt s2 i = some cLParen ∨ sliceAt s2 i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hagree : ∀ i, i < len locked →
        sliceAt locked i = some cOne → sliceAt s1 i = sliceAt s2 i)
      (hr1 : can_be_valid s1 locked = ok r1)
      (hr2 : can_be_valid s2 locked = ok r2) :
      r1 = r2 := by
    have hlen1 : (s1.val.length : Nat) = locked.val.length := h1
    have hlen2 : (s2.val.length : Nat) = locked.val.length := h2
    -- The two strings have the same length.
    have hs12 : s1.val.length = s2.val.length := by rw [hlen1, hlen2]
    -- Agreement on locked positions, in the form needed by the loop lemmas.
    have Agr : ∀ j, j < locked.val.length → locked.val[j]? = some (49#u8) →
        s1.val[j]? = s2.val[j]? := by
      intro j hj hlock
      have hjlen : j < len locked := hj
      -- From `locked.val[j]? = some 49` we get `sliceAt locked j = some cOne`.
      have hlock_one : sliceAt locked j = some cOne := by
        unfold sliceAt byteAt
        rw [hlock]
        rfl
      have hagree' : sliceAt s1 j = sliceAt s2 j := hagree j hjlen hlock_one
      -- Unfold to Option U8 equalities and strip `.val` using injectivity of `U8.val`.
      have h1' : (s1.val[j]?.map fun c => c.val) = (s2.val[j]?.map fun c => c.val) :=
        hagree'
      -- Case split on the two options; the value coercion determines equality.
      cases hA : s1.val[j]? with
      | none =>
        cases hB : s2.val[j]? with
        | none => rfl
        | some b =>
          rw [hA, hB] at h1'; exact absurd h1' (by simp)
      | some a =>
        cases hB : s2.val[j]? with
        | none =>
          rw [hA, hB] at h1'; exact absurd h1' (by simp)
        | some b =>
          rw [hA, hB] at h1'
          simp only [Option.map_some] at h1'
          have hval : (↑a : Nat) = (↑b : Nat) := Option.some.inj h1'
          have hab : a = b := by exact?
          exact congrArg Option.some hab
    -- The two computations agree, hence the results agree.
    have hn1 : ((Slice.len s1 : Nat)) = s1.val.length := Slice.len_val s1
    have hn2 : ((Slice.len s2 : Nat)) = s2.val.length := Slice.len_val s2
    have hlen1' : s1.val.length = locked.val.length := h1
    have hlen2' : s2.val.length = locked.val.length := h2
    have hne1 : Slice.len s1 ≠ 0#usize := by
      intro hc
      have hz : ((Slice.len s1 : Nat)) = 0 := by rw [hc]; rfl
      have hlen0 : s1.val.length = 0 := by rw [← hn1, hz]
      have hlock0 : locked.val.length = 0 := by rw [← hlen1', hlen0]
      have : len locked = 0 := hlock0
      omega
    have hlen_eq : Slice.len s1 = Slice.len s2 := by
      have hnat : ((Slice.len s1 : Nat)) = ((Slice.len s2 : Nat)) := by
        rw [hn1, hn2]; exact hs12
      have key : ∀ x y : Std.Usize, (x : Nat) = (y : Nat) → x = y := fun x y hxy =>
        UScalar.val_eq_imp_iff.mpr hxy
      exact key _ _ hnat
    have hN : Slice.len s2 = Slice.len s1 := hlen_eq.symm
    have hnl : ((Slice.len locked : Nat)) = locked.val.length := Slice.len_val locked
    have hcomp : can_be_valid s1 locked = can_be_valid s2 locked := by
      unfold can_be_valid
      rw [hN]
      by_cases hzero : Slice.len s1 = 0#usize
      · rw [if_pos hzero, if_pos hzero]
      · rw [if_neg hzero, if_neg hzero]
        set n := Slice.len s1 with hndef
        -- both do-blocks share the same parity bind; peel it with `bind_congr`
        refine bind_congr (x := n % 2#usize) (fun i => ?_)
        -- goal: `if i != 0 then ok false else BODY_s1 = ... BODY_s2`
        by_cases hb : (i != 0#usize) = true
        · rw [if_pos hb, if_pos hb]
        · rw [if_neg hb, if_neg hb]
          have e0 := loop0_eq s1 s2 locked n (Slice.len locked)
            hnl hlen1 hlen2 Agr n true 0#i64 0#usize (by simp)
          have e1 := loop1_eq s1 s2 locked (Slice.len locked)
            hnl hlen1 hlen2 Agr
          dsimp only
          rw [e0]
          refine bind_congr
            (x := can_be_valid_loop0 s2 locked n locked.len true 0#i64 0#usize)
            (f := fun ok1 => can_be_valid_loop1 s1 locked locked.len ok1 0#i64 n)
            (g := fun ok1 => can_be_valid_loop1 s2 locked locked.len ok1 0#i64 n)
            (fun ok1 => e1 n ok1 0#i64 n rfl)
    rw [hcomp] at hr1
    exact ok_ret_inj (hr1.symm.trans hr2)

  theorem spec_8_neg :
      ¬ (∀ (s1 s2 locked : Slice Std.U8) (r1 r2 : Bool)
        (h1 : len s1 = len locked)
        (h2 : len s2 = len locked)
        (hne : 1 ≤ len locked)
        (hs1 : ∀ i, i < len locked →
          sliceAt s1 i = some cLParen ∨ sliceAt s1 i = some cRParen)
        (hs2 : ∀ i, i < len locked →
          sliceAt s2 i = some cLParen ∨ sliceAt s2 i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hagree : ∀ i, i < len locked →
          sliceAt locked i = some cOne → sliceAt s1 i = sliceAt s2 i)
        (hr1 : can_be_valid s1 locked = ok r1)
        (hr2 : can_be_valid s2 locked = ok r2), r1 = r2) := by
    sorry

  /-- Let n = len(s). Define sequences s' and locked' of length n by s'[i] = '(' if s[n-1-i] = ')' and s'[i] = ')' otherwise, and locked'[i] = locked[n-1-i], for every i with 0 <= i < n. Then for any result r returned by can_be_valid(s, locked) and any result r' returned by can_be_valid(s', locked'), we have r = r'.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_9 (s locked : Slice Std.U8) (r r' : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r)
      (hr' : can_be_valid (mirrorSlice s) (reverseSlice locked) = ok r') :
      r = r' := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r r' : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r)
        (hr' : can_be_valid (mirrorSlice s) (reverseSlice locked) = ok r'), r = r') := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if r = true then for every k with 0 <= k <= len(s), 2 * C(k) <= k, where C(k) is the number of indices i with 0 <= i < k, locked[i] = '1', and s[i] = ')'.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_10 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      r = true →
        ∀ k, k ≤ len s → 2 * lockedCountUpTo s locked cRParen k ≤ k := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), r = true →
          ∀ k, k ≤ len s → 2 * lockedCountUpTo s locked cRParen k ≤ k) := by
    sorry

  /-- Whenever can_be_valid(s, locked) returns a result r, if r = true then for every k with 0 <= k <= len(s), 2 * D(k) <= len(s) - k, where D(k) is the number of indices i with k <= i < len(s), locked[i] = '1', and s[i] = '('.
    Preconditions: len(s) = len(locked); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), locked[i] is '0' or '1'. -/
  theorem spec_11 (s locked : Slice Std.U8) (r : Bool)
      (hlen : len s = len locked)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hlocked : ∀ i, i < len locked →
        sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
      (hr : can_be_valid s locked = ok r) :
      r = true →
        ∀ k, k ≤ len s → 2 * lockedCountFrom s locked cLParen k ≤ len s - k := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (s locked : Slice Std.U8) (r : Bool)
        (hlen : len s = len locked)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hlocked : ∀ i, i < len locked →
          sliceAt locked i = some cZero ∨ sliceAt locked i = some cOne)
        (hr : can_be_valid s locked = ok r), r = true →
          ∀ k, k ≤ len s → 2 * lockedCountFrom s locked cLParen k ≤ len s - k) := by
    sorry

  /-- Let s, lockedA, lockedB satisfy the preconditions with len(s) = len(lockedA) = len(lockedB). If for every i with 0 <= i < len(s), lockedB[i] = '1' implies lockedA[i] = '1', then for any result rA returned by can_be_valid(s, lockedA) and any result rB returned by can_be_valid(s, lockedB), if rA = true then rB = true.
    Preconditions: len(s) = len(lockedA) = len(lockedB); len(s) >= 1; for every i with 0 <= i < len(s), s[i] is '(' or ')'; for every i with 0 <= i < len(s), lockedA[i] and lockedB[i] are '0' or '1'. -/
  theorem spec_12 (s lockedA lockedB : Slice Std.U8) (rA rB : Bool)
      (h1 : len s = len lockedA)
      (h2 : len s = len lockedB)
      (hne : 1 ≤ len s)
      (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
      (hA : ∀ i, i < len s →
        sliceAt lockedA i = some cZero ∨ sliceAt lockedA i = some cOne)
      (hB : ∀ i, i < len s →
        sliceAt lockedB i = some cZero ∨ sliceAt lockedB i = some cOne)
      (hmono : ∀ i, i < len s →
        sliceAt lockedB i = some cOne → sliceAt lockedA i = some cOne)
      (hrA : can_be_valid s lockedA = ok rA)
      (hrB : can_be_valid s lockedB = ok rB) :
      rA = true → rB = true := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (s lockedA lockedB : Slice Std.U8) (rA rB : Bool)
        (h1 : len s = len lockedA)
        (h2 : len s = len lockedB)
        (hne : 1 ≤ len s)
        (hs : ∀ i, i < len s → sliceAt s i = some cLParen ∨ sliceAt s i = some cRParen)
        (hA : ∀ i, i < len s →
          sliceAt lockedA i = some cZero ∨ sliceAt lockedA i = some cOne)
        (hB : ∀ i, i < len s →
          sliceAt lockedB i = some cZero ∨ sliceAt lockedB i = some cOne)
        (hmono : ∀ i, i < len s →
          sliceAt lockedB i = some cOne → sliceAt lockedA i = some cOne)
        (hrA : can_be_valid s lockedA = ok rA)
        (hrB : can_be_valid s lockedB = ok rB), rA = true → rB = true) := by
    sorry

  end AegisSpec.CanBeValid
