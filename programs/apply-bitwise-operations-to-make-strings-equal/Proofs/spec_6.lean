import Aegis.MakeStringsEqual.Code.Funs

/-
Proof of `spec_6` (apply-bitwise-operations-to-make-strings-equal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MakeStringsEqual.make_strings_equal`

LeetCode problem `apply-bitwise-operations-to-make-strings-equal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.MakeStringsEqual

namespace AegisSpec.MakeStringsEqual

#print Aeneas.Std.loop

/-- Recursion equation for loop0 when out of range. -/
theorem loop0_ge (s : Slice Std.U8) (init : Bool) (i : Usize) (hi : ¬ (i:Nat) < s.val.length) :
    make_strings_equal_loop0 s init i = Result.ok init := by
  unfold make_strings_equal_loop0 Aeneas.Std.loop
  simp only [make_strings_equal_loop0.body]
  have hni : ¬ (i < s.len) := by
    intro hlt
    exact hi (by simpa using hlt)
  rw [if_neg hni]
  show Result.ok (ControlFlow.done init) >>= _ = Result.ok init
  exact bind_tc_ok _ _

theorem slice_getElem?_pos (s : Aeneas.Std.Slice Std.U8) (i : Usize)
    (h : (i:Nat) < s.val.length) : s[i]? = some (s.val[i.val]) := by
  simp

/-- Recursion equation for loop1 when out of range. -/
theorem loop1_ge (target : Slice Std.U8) (init : Bool) (i : Usize) (hi : ¬ (i:Nat) < target.val.length) :
    make_strings_equal_loop1 target init i = Result.ok init := by
  unfold make_strings_equal_loop1 Aeneas.Std.loop
  simp only [make_strings_equal_loop1.body]
  have hni : ¬ (i < target.len) := by
    intro hlt
    exact hi (by simpa using hlt)
  rw [if_neg hni]
  show Result.ok (ControlFlow.done init) >>= _ = Result.ok init
  exact bind_tc_ok _ _

/-- In-range value of `Slice.index_usize`. -/
theorem index_usize_lt (s : Aeneas.Std.Slice Std.U8) (i : Usize)
    (h : (i:Nat) < s.val.length) : s.index_usize i = Result.ok (s.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [slice_getElem?_pos s i h]

theorem usize_lt_bound (i : Usize) : i.val < 2 ^ UScalarTy.Usize.numBits :=
  UScalar.hmax i

/-- The length of a slice's underlying list equals its recorded length. -/
theorem slice_length_eq (s : Slice Std.U8) : s.val.length = s.leng :=
  Data.ListN.ListN_length s.list

/-- The recorded length of a slice is bounded by `Usize.max`. -/
theorem slice_length_le_max (s : Slice Std.U8) : s.val.length ≤ Usize.max := by
  rw [slice_length_eq]; exact s.bound

#print Aeneas.Std.UScalar

theorem usize_max_lt_bound : (Usize.max : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  simp only [Aeneas.Std.Usize.max]
  have hb : Aeneas.Std.Usize.numBits = UScalarTy.Usize.numBits := by
    norm_num [Aeneas.Std.Usize.numBits, UScalarTy.Usize]
  rw [hb]
  have h : (0:ℕ) < 2 ^ UScalarTy.Usize.numBits := pow_pos (by norm_num) _
  omega

/-- In-range increment of a `Usize` in the Result monad. -/
theorem usize_succ_ok (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, h⟩ := by
  show Aeneas.Std.UScalar.add i _ = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNatCore
  have h1 : ((1#usize : Usize) : Nat) = 1 := rfl
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq, h1]
  rw [dif_pos h]
  rfl


def byteValAt (l : List Std.U8) (i : Nat) : Option Nat := (l[i]?).map (fun b => b.val)

def atOne (l : List Std.U8) (i : Nat) : Prop := byteValAt l i = some 49

def atZero (l : List Std.U8) (i : Nat) : Prop := byteValAt l i = some 48

def hasOneList (l : List Std.U8) : Prop := ∃ i : Nat, i < l.length ∧ atOne l i

def isBinaryList (l : List Std.U8) : Prop := ∀ b ∈ l, b.val = 48 ∨ b.val = 49

def isAllZeroList (l : List Std.U8) : Prop := ∀ b ∈ l, b.val = 48

def stepChain (u v : List Std.U8) : Prop :=
  ∃ i j : Nat, i < u.length ∧ j < u.length ∧ i ≠ j ∧ v.length = u.length ∧
    (atOne v i ↔ (atOne u i ∨ atOne u j)) ∧
    (atOne v j ↔ Xor (atOne u i) (atOne u j)) ∧
    (∀ m : Nat, m < u.length → m ≠ i → m ≠ j → byteValAt v m = byteValAt u m)

def reachable (s target : Slice Std.U8) : Prop :=
  ∃ (k : Nat) (u : Nat → List Std.U8),
    u 0 = s.val ∧ u k = target.val ∧
    (∀ t : Nat, t ≤ k → (u t).length = s.val.length ∧ isBinaryList (u t)) ∧
    (∀ t : Nat, t < k → stepChain (u t) (u (t + 1)))

/-- Value of the loop0 body in range. -/
theorem loop0_body_lt (s : Slice Std.U8) (init : Bool) (i : Usize)
    (h : (i:Nat) < s.val.length)
    (hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    make_strings_equal_loop0.body s init i =
      Result.ok (ControlFlow.cont
        (if s.val[i.val] = 49#u8 then true else init, ⟨i.val + 1, hbound⟩)) := by
  have hlt : i < s.len := by simpa using h
  unfold make_strings_equal_loop0.body
  rw [if_pos hlt, index_usize_lt s i h,
    show (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, hbound⟩ from
      usize_succ_ok i hbound]
  simp only [bind_ok]
  split_ifs with hc <;> simp only [bind_ok]

/-- One in-range iteration of loop0. -/
theorem loop0_lt (s : Slice Std.U8) (init : Bool) (i : Usize)
    (h : (i:Nat) < s.val.length)
    (hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    make_strings_equal_loop0 s init i =
      make_strings_equal_loop0 s (if s.val[i.val] = 49#u8 then true else init)
        ⟨i.val + 1, hbound⟩ := by
  have hlt : i < s.len := by simpa using h
  conv_lhs => unfold make_strings_equal_loop0 Aeneas.Std.loop
  simp only [loop0_body_lt s init i h hbound, bind_ok]
  rfl

/-- Characterization of loop0: it computes whether any byte at index ≥ i equals 49. -/
theorem loop0_char (s : Slice Std.U8) (init : Bool) (i : Usize) :
    make_strings_equal_loop0 s init i =
      Result.ok (init || (s.val.drop (i:Nat)).any (fun b => b = 49#u8)) := by
  -- strong induction on the distance from `i` to the length
  have key : ∀ m : ℕ, ∀ (i : Usize) (init : Bool),
      s.val.length - (i:Nat) = m →
      make_strings_equal_loop0 s init i =
        Result.ok (init || (s.val.drop (i:Nat)).any (fun b => b = 49#u8)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i init hdiff
      by_cases hi : (i:Nat) < s.val.length
      · -- in range: one step
        have hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h1 := slice_length_le_max s
          have h2 := usize_max_lt_bound; omega
        have hstep := loop0_lt s init i hi hbound
        have hnext : ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat) = (i:Nat) + 1 := rfl
        have hdiff2 : s.val.length - ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat) < m := by
          rw [hnext]; omega
        have ih_apply := ih _ hdiff2 (⟨(i:Nat) + 1, hbound⟩ : Usize)
          (if s.val[i.val] = 49#u8 then true else init) rfl
        rw [hstep, ih_apply]
        congr 1
        -- arithmetic of the `any` over the dropped list
        have hcons := List.drop_eq_getElem_cons (l := s.val) hi
        rw [show (s.val.drop ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat))
              = s.val.drop ((i:Nat) + 1) from by rw [hnext]]
        rw [show (s.val.drop (i:Nat)) = s.val[i.val] :: s.val.drop ((i:Nat) + 1) from hcons]
        simp only [List.any_cons]
        by_cases hc : s.val[i.val] = 49#u8
        · simp [hc]
        · simp [hc]
      · -- out of range: loop0_ge and the dropped list is empty
        rw [loop0_ge s init i hi]
        have hempty : s.val.drop (i:Nat) = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hi)
        rw [hempty]
        simp
  exact key (s.val.length - (i:Nat)) i init rfl

/-- make_strings_equal returns a result r and does not fail. The Boolean r is true if and only if the following two propositions have the same truth value: (A) there exists an index i with 0 <= i < n such that s[i] = 49; (B) there exists an index j with 0 <= j < n such that target[j] = 49. Equivalently, r is true exactly when either both s and target contain at least one '1', or both consist entirely of '0's.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and for every i with 0 <= i < n, s[i] is either 48 (ASCII '0') or 49 (ASCII '1'), and target[i] is either 48 or 49. -/
theorem spec_1
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r : Bool, make_strings_equal s target = ok r ∧
      (r = true ↔ (hasOneList s.val ↔ hasOneList target.val)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r : Bool, make_strings_equal s target = ok r ∧
      (r = true ↔ (hasOneList s.val ↔ hasOneList target.val))) := by
  sorry

/-- For every pair of inputs satisfying the preconditions, make_strings_equal returns some Boolean value r; it does not fail, panic, overflow, or access an index outside 0 <= i < n.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_2
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r : Bool, make_strings_equal s target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r : Bool, make_strings_equal s target = ok r) := by
  sorry

/-- Let r1 be the Boolean returned for inputs (s, target), and let r2 be the Boolean returned for inputs (target, s), where the two arguments are swapped. Then r1 = r2.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_3
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    ∃ r1 r2 : Bool,
      make_strings_equal s target = ok r1 ∧ make_strings_equal target s = ok r2 ∧ r1 = r2 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), ∃ r1 r2 : Bool,
      make_strings_equal s target = ok r1 ∧ make_strings_equal target s = ok r2 ∧ r1 = r2) := by
  sorry

/-- For every m with 2 <= m <= 100000 and every binary slices s2 and target2 of length m, if the statement 'there exists i with 0 <= i < m and s2[i] = 49' has the same truth value as 'there exists i with 0 <= i < n and s[i] = 49', and likewise 'there exists j with 0 <= j < m and target2[j] = 49' has the same truth value as 'there exists j with 0 <= j < n and target[j] = 49', then make_strings_equal s2 target2 returns the same Boolean value as make_strings_equal s target.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_4
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val)
    (m : Nat) (s2 target2 : Slice Std.U8)
    (hms : m = s2.val.length) (hmt : m = target2.val.length)
    (hmlo : 2 ≤ m) (hmhi : m ≤ 100000)
    (hs2 : isBinaryList s2.val) (ht2 : isBinaryList target2.val)
    (hone_s : hasOneList s2.val ↔ hasOneList s.val)
    (hone_t : hasOneList target2.val ↔ hasOneList target.val) :
    ∃ r : Bool, make_strings_equal s2 target2 = ok r ∧ make_strings_equal s target = ok r := by
  sorry

theorem spec_4_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val)
    (m : Nat) (s2 target2 : Slice Std.U8)
    (hms : m = s2.val.length) (hmt : m = target2.val.length)
    (hmlo : 2 ≤ m) (hmhi : m ≤ 100000)
    (hs2 : isBinaryList s2.val) (ht2 : isBinaryList target2.val)
    (hone_s : hasOneList s2.val ↔ hasOneList s.val)
    (hone_t : hasOneList target2.val ↔ hasOneList target.val), ∃ r : Bool, make_strings_equal s2 target2 = ok r ∧ make_strings_equal s target = ok r) := by
  sorry

/-- Whenever make_strings_equal returns true for s and target, there exist k >= 0 and byte arrays u_0, u_1, ..., u_k of length n, each entry being 48 or 49, such that u_0 = s, u_k = target, and for every t with 0 <= t < k there are distinct indices i and j with 0 <= i,j < n for which: (a) u_{t+1}[i] = 49 if and only if u_t[i] = 49 or u_t[j] = 49; (b) u_{t+1}[j] = 49 if and only if exactly one of u_t[i] and u_t[j] equals 49; and (c) u_{t+1}[m] = u_t[m] for every m with 0 <= m < n and m not in {i,j}.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_5
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok true → reachable s target := by
  sorry

theorem spec_5_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok true → reachable s target) := by
  sorry

/-- A single step preserves the property "contains at least one one". -/
theorem step_onePreserving {u v : List Std.U8} (h : stepChain u v) :
    hasOneList u ↔ hasOneList v := by
  obtain ⟨i, j, hi, hj, hij, hlen, hvi, hvj, hrest⟩ := h
  have hidx : ∀ {a : Nat}, a < v.length → a < u.length := fun ha => hlen ▸ ha
  have hvlen : ∀ {a : Nat}, a < u.length → a < v.length := fun ha => hlen.symm ▸ ha
  constructor
  · rintro ⟨p, hp, hpone⟩
    by_cases hpi : p = i
    · refine ⟨i, hvlen hi, ?_⟩
      have : atOne u i := hpi ▸ hpone
      rw [hvi]; exact Or.inl this
    · by_cases hpj : p = j
      · refine ⟨i, hvlen hi, ?_⟩
        have : atOne u j := hpj ▸ hpone
        rw [hvi]; exact Or.inr this
      · refine ⟨p, hvlen hp, ?_⟩
        show byteValAt v p = some 49
        rw [hrest p hp hpi hpj]
        exact hpone
  · rintro ⟨p, hp, hpone⟩
    by_cases hpi : p = i
    · have := hvi.mp (hpi ▸ hpone)
      rcases this with h1 | h2
      · exact ⟨i, hi, h1⟩
      · exact ⟨j, hj, h2⟩
    · by_cases hpj : p = j
      · have := hvj.mp (hpj ▸ hpone)
        rcases this with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨i, hi, h1⟩
        · exact ⟨j, hj, h2⟩
      · refine ⟨p, hidx hp, ?_⟩
        show atOne u p
        show byteValAt u p = some 49
        rw [← hrest p (hidx hp) hpi hpj]
        exact hpone

/-- Along a chain of steps, "contains at least one one" is invariant from time 0. -/
theorem chain_onePreserving {u : Nat → List Std.U8} (k : Nat)
    (hstep : ∀ t : Nat, t < k → stepChain (u t) (u (t + 1))) :
    ∀ t, t ≤ k → (hasOneList (u t) ↔ hasOneList (u 0)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hstep_m : stepChain (u m) (u (m + 1)) := hstep m (Nat.lt_of_succ_le hm)
    rw [← step_onePreserving hstep_m, ih hm']

/-- Value of the loop1 body in range. -/
theorem loop1_body_lt (target : Slice Std.U8) (init : Bool) (i : Usize)
    (h : (i:Nat) < target.val.length)
    (hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    make_strings_equal_loop1.body target init i =
      Result.ok (ControlFlow.cont
        (if target.val[i.val] = 49#u8 then true else init, ⟨i.val + 1, hbound⟩)) := by
  have hlt : i < target.len := by simpa using h
  unfold make_strings_equal_loop1.body
  rw [if_pos hlt, index_usize_lt target i h,
    show (i + 1#usize : Result Usize) = Result.ok ⟨i.val + 1, hbound⟩ from
      usize_succ_ok i hbound]
  simp only [bind_ok]
  split_ifs with hc <;> simp only [bind_ok]

/-- One in-range iteration of loop1. -/
theorem loop1_lt (target : Slice Std.U8) (init : Bool) (i : Usize)
    (h : (i:Nat) < target.val.length)
    (hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    make_strings_equal_loop1 target init i =
      make_strings_equal_loop1 target (if target.val[i.val] = 49#u8 then true else init)
        ⟨i.val + 1, hbound⟩ := by
  have hlt : i < target.len := by simpa using h
  conv_lhs => unfold make_strings_equal_loop1 Aeneas.Std.loop
  simp only [loop1_body_lt target init i h hbound, bind_ok]
  rfl

/-- Characterization of loop1: it computes whether any byte at index ≥ i equals 49. -/
theorem loop1_char (target : Slice Std.U8) (init : Bool) (i : Usize) :
    make_strings_equal_loop1 target init i =
      Result.ok (init || (target.val.drop (i:Nat)).any (fun b => b = 49#u8)) := by
  have key : ∀ m : ℕ, ∀ (i : Usize) (init : Bool),
      target.val.length - (i:Nat) = m →
      make_strings_equal_loop1 target init i =
        Result.ok (init || (target.val.drop (i:Nat)).any (fun b => b = 49#u8)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i init hdiff
      by_cases hi : (i:Nat) < target.val.length
      · have hbound : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h1 := slice_length_le_max target
          have h2 := usize_max_lt_bound; omega
        have hstep := loop1_lt target init i hi hbound
        have hnext : ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat) = (i:Nat) + 1 := rfl
        have hdiff2 : target.val.length - ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat) < m := by
          rw [hnext]; omega
        have ih_apply := ih _ hdiff2 (⟨(i:Nat) + 1, hbound⟩ : Usize)
          (if target.val[i.val] = 49#u8 then true else init) rfl
        rw [hstep, ih_apply]
        congr 1
        have hcons := List.drop_eq_getElem_cons (l := target.val) hi
        rw [show (target.val.drop ((⟨(i:Nat) + 1, hbound⟩ : Usize) : Nat))
              = target.val.drop ((i:Nat) + 1) from by rw [hnext]]
        rw [show (target.val.drop (i:Nat)) = target.val[i.val] :: target.val.drop ((i:Nat) + 1) from hcons]
        simp only [List.any_cons]
        by_cases hc : target.val[i.val] = 49#u8
        · simp [hc]
        · simp [hc]
      · rw [loop1_ge target init i hi]
        have hempty : target.val.drop (i:Nat) = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hi)
        rw [hempty]
        simp
  exact key (target.val.length - (i:Nat)) i init rfl

/-- `(l.any (· = 49)) = true` iff `l` contains a byte equal to 49. -/
theorem any_eq_true_iff_hasOneList (l : List Std.U8) :
    (l.any (fun b => b = 49#u8) = true) ↔ hasOneList l := by
  constructor
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨b, hb, hbeq⟩ := h
    -- find the index of b in l
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hb
    refine ⟨i, hi, ?_⟩
    show byteValAt l i = some 49
    have hb49 : b = 49#u8 := by
      simpa using hbeq
    rw [byteValAt, List.getElem?_eq_getElem hi, hieq, hb49]
    rfl
  · rintro ⟨i, hi, hione⟩
    rw [List.any_eq_true]
    refine ⟨l[i], List.getElem_mem hi, ?_⟩
    have hval : byteValAt l i = some 49 := hione
    rw [byteValAt, List.getElem?_eq_getElem hi] at hval
    have hv : (l[i]).val = 49 := Option.some.injEq _ _ ▸ hval
    show decide (l[i] = 49#u8) = true
    refine decide_eq_true_eq.mpr ?_
    have h49 : ((49#u8 : Std.U8)).val = 49 := rfl
    have : (l[i]).val = (49#u8 : Std.U8).val := by rw [hv, h49]
    exact UScalar.val_eq_imp_iff.mpr this

/-- Whenever make_strings_equal returns false for s and target, there do not exist k >= 0 and byte arrays u_0, u_1, ..., u_k of length n, each entry being 48 or 49, such that u_0 = s, u_k = target, and for every t with 0 <= t < k there are distinct indices i and j with 0 <= i,j < n for which: (a) u_{t+1}[i] = 49 if and only if u_t[i] = 49 or u_t[j] = 49; (b) u_{t+1}[j] = 49 if and only if exactly one of u_t[i] and u_t[j] equals 49; and (c) u_{t+1}[m] = u_t[m] for every m with 0 <= m < n and m not in {i,j}.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_6
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok false → ¬ reachable s target := by
  intro hfalse hreach
  obtain ⟨k, u, hu0, huk, hprop, hstep⟩ := hreach
  -- The operation preserves "contains at least one one", so s and target
  -- agree on whether they contain a one.
  have hiff : hasOneList s.val ↔ hasOneList target.val := by
    have := chain_onePreserving k hstep k (le_refl k)
    rw [hu0, huk] at this
    exact this.symm
  -- Compute the returned value of make_strings_equal.
  have h0s := loop0_char s false 0#usize
  have h0t := loop1_char target false 0#usize
  have hzero : ((0#usize : Usize) : Nat) = 0 := rfl
  have hdrop_s : s.val.drop ((0#usize : Usize) : Nat) = s.val := by rw [hzero]; simp
  have hdrop_t : target.val.drop ((0#usize : Usize) : Nat) = target.val := by rw [hzero]; simp
  rw [hdrop_s] at h0s
  rw [hdrop_t] at h0t
  -- make_strings_equal computes the equality of the two "any" flags.
  have hcomp : make_strings_equal s target =
      ok (decide (((s.val.any (fun b => b = 49#u8)) = (target.val.any (fun b => b = 49#u8))))) := by
    unfold make_strings_equal
    rw [h0s, h0t]
    simp only [bind_ok]
    congr 1
  -- From hfalse, the two "any" flags differ.
  rw [hcomp] at hfalse
  -- Translate hasOneList into the "any" flags.
  rw [← any_eq_true_iff_hasOneList s.val, ← any_eq_true_iff_hasOneList target.val] at hiff
  -- Now derive a contradiction.
  set A := s.val.any (fun b => b = 49#u8) with hA
  set T := target.val.any (fun b => b = 49#u8) with hT
  -- hfalse : ok (decide (A = T)) = ok false, so decide (A = T) = false
  have hAT : decide (A = T) = false := by simpa using hfalse
  -- hiff : (A = true) ↔ (T = true)
  cases hA <;> cases hT <;> simp_all

theorem spec_6_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false → ¬ reachable s target) := by
  sorry

/-- If make_strings_equal returns false, then exactly one of the following two cases holds: (1) every entry of s is 48 and there exists j with 0 <= j < n such that target[j] = 49; or (2) every entry of target is 48 and there exists i with 0 <= i < n such that s[i] = 49.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_7
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok false →
      Xor (isAllZeroList s.val ∧ hasOneList target.val)
        (isAllZeroList target.val ∧ hasOneList s.val) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false →
      Xor (isAllZeroList s.val ∧ hasOneList target.val)
        (isAllZeroList target.val ∧ hasOneList s.val)) := by
  sorry

end AegisSpec.MakeStringsEqual
