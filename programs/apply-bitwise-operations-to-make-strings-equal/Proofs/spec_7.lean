import Aegis.MakeStringsEqual.Code.Funs

/-
Proof of `spec_7` (apply-bitwise-operations-to-make-strings-equal).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.MakeStringsEqual.make_strings_equal`

LeetCode problem `apply-bitwise-operations-to-make-strings-equal`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MakeStringsEqual

namespace AegisSpec.MakeStringsEqual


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

/-- Whenever make_strings_equal returns false for s and target, there do not exist k >= 0 and byte arrays u_0, u_1, ..., u_k of length n, each entry being 48 or 49, such that u_0 = s, u_k = target, and for every t with 0 <= t < k there are distinct indices i and j with 0 <= i,j < n for which: (a) u_{t+1}[i] = 49 if and only if u_t[i] = 49 or u_t[j] = 49; (b) u_{t+1}[j] = 49 if and only if exactly one of u_t[i] and u_t[j] equals 49; and (c) u_{t+1}[m] = u_t[m] for every m with 0 <= m < n and m not in {i,j}.
  Preconditions: Let n = len(s). The inputs satisfy n = len(target), 2 <= n <= 100000, and all entries of s and target are either 48 or 49. -/
theorem spec_6
    {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val) :
    make_strings_equal s target = ok false → ¬ reachable s target := by
  sorry

theorem spec_6_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false → ¬ reachable s target) := by
  sorry

namespace MakeStringsEqualChar

theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x' => Aeneas.Std.loop body x'
            | done x => ok x) := by
  have hmono : Lean.Order.monotone
      (fun (f : α → Result β) (y : α) =>
        (do let r ← body y
            match r with
              | cont x' => f x'
              | done x => ok x)) := by
    intro f g hfg y
    apply Lean.Order.MonoBind.bind_mono_right
    intro r
    cases r with
    | cont x' => exact hfg x'
    | done x => exact Lean.Order.PartialOrder.rel_refl
  have key := Lean.Order.fix_eq (f := fun (f : α → Result β) =>
      fun (y : α) =>
        (do let r ← body y
            match r with
              | cont x' => f x'
              | done x => ok x)) hmono
  conv_lhs => unfold Aeneas.Std.loop
  rfl

theorem index_usize_inrange (s : Slice Std.U8) (i : Std.Usize) (h : (i : Nat) < s.val.length) :
    s.index_usize i = ok (s.val[(i : Nat)]) := by
  have hs : s.val[(i : Nat)]? = some (s.val[(i : Nat)]) := List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [show s[i]? = s.val[(i : Nat)]? from rfl, hs]

open Aeneas.Std in
theorem numBits_Usize_ge : 32 ≤ UScalarTy.numBits UScalarTy.Usize := by
  unfold Aeneas.Std.UScalarTy.numBits
  show 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_bound (v : Nat) (h : v < 2 ^ 32) : v < 2 ^ UScalarTy.Usize.numBits := by
  calc v < 2 ^ 32 := h
    _ ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by norm_num) numBits_Usize_ge

open Aeneas.Std in
theorem usize_add_one (i : Std.Usize) (h : (i : Nat) + 1 < 2 ^ 32) :
    i + 1#usize = ok (⟨(i : Nat) + 1, by
      have : (i : Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
        calc (i : Nat) + 1 < 2 ^ 32 := h
          _ ≤ 2 ^ UScalarTy.Usize.numBits :=
              Nat.pow_le_pow_right (by norm_num) numBits_Usize_ge
      exact this⟩ : Std.Usize) := by
  show UScalar.add i 1#usize = _
  unfold UScalar.add
  show UScalar.tryMk UScalarTy.Usize ((i : Nat) + 1) = _
  have hcb : UScalar.check_bounds UScalarTy.Usize ((i:Nat)+1) = true := by
    unfold UScalar.check_bounds
    rw [decide_eq_true_iff]
    have : (i:Nat)+1 < 2 ^ UScalarTy.Usize.numBits := by
      calc (i:Nat)+1 < 2 ^ 32 := h
        _ ≤ 2 ^ UScalarTy.Usize.numBits :=
            Nat.pow_le_pow_right (by norm_num) numBits_Usize_ge
    exact this
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [hcb, dif_pos]
  rfl

theorem loop0_char (s : Slice Std.U8) (b : Bool) (i : Std.Usize)
    (hlen : s.val.length < 2 ^ 32) :
    make_strings_equal_loop0 s b i =
      ok (b || decide (∃ k : Nat, k < s.val.length ∧ (i : Nat) ≤ k ∧
        byteValAt s.val k = some 49)) := by
  have key : ∀ m : Nat, ∀ (c : Bool), ∀ (i : Std.Usize), (s.val.length : Nat) - (i : Nat) = m →
      make_strings_equal_loop0 s c i =
        ok (c || decide (∃ k : Nat, k < s.val.length ∧ (i : Nat) ≤ k ∧
          byteValAt s.val k = some 49)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c i hi
      by_cases hlt : (i : Nat) < s.val.length
      · have hilt : i < s.len := hlt
        have hbound : (i : Nat) + 1 < 2 ^ 32 := by
          have h : (i : Nat) < s.val.length := hlt
          omega
        have hadd : i + 1#usize = ok (⟨(i : Nat) + 1, usize_bound _ hbound⟩ : Std.Usize) :=
          usize_add_one i hbound
        have hidx : s.index_usize i = ok (s.val[(i:Nat)]) := index_usize_inrange s i hlt
        have hbody_eq : make_strings_equal_loop0 s c i
            = make_strings_equal_loop0 s
                (if s.val[(i:Nat)] = 49#u8 then true else c)
                (⟨(i : Nat) + 1, usize_bound _ hbound⟩ : Std.Usize) := by
          rw [show make_strings_equal_loop0 s c i
              = Aeneas.Std.loop (fun x => match x with
                  | (s_has_one1, i1) => make_strings_equal_loop0.body s s_has_one1 i1) (c, i) from rfl,
              loop_step]
          simp only [make_strings_equal_loop0.body, if_pos hilt, hidx, hadd]
          simp only [bind_ok]
          split <;> simp only [bind_ok] <;> rfl
        have hmeasure : (s.val.length : Nat) - ((⟨(i : Nat) + 1, usize_bound _ hbound⟩ :
            Std.Usize) : Nat) < m := by
          show (s.val.length : Nat) - ((i : Nat) + 1) < m
          omega
        by_cases h49 : s.val[(i:Nat)] = 49#u8
        · rw [hbody_eq, if_pos h49]
          have hrec := ih _ hmeasure (true) _ rfl
          rw [hrec]
          have hex_exists : ∃ k : Nat, k < s.val.length ∧ (i : Nat) ≤ k ∧
              byteValAt s.val k = some 49 := by
            refine ⟨(i : Nat), ?_, le_refl _, ?_⟩
            · omega
            · show (s.val[(i:Nat)]?).map (fun b => b.val) = some 49
              rw [show s.val[(i:Nat)]? = some (s.val[(i:Nat)]) from
                List.getElem?_eq_getElem hlt, h49]
              rfl
          rw [decide_eq_true hex_exists, Bool.or_true]
          rfl
        · rw [hbody_eq, if_neg h49]
          have hrec := ih _ hmeasure c _ rfl
          have hnext : ((⟨(i : Nat) + 1, usize_bound _ hbound⟩ :
              Std.Usize) : Nat) = (i : Nat) + 1 := rfl
          rw [hnext] at hrec
          rw [hrec]
          have hbyte_i : byteValAt s.val (i : Nat) ≠ some 49 := by
            show (s.val[(i:Nat)]?).map (fun b => b.val) ≠ some 49
            rw [show s.val[(i:Nat)]? = some (s.val[(i:Nat)]) from
              List.getElem?_eq_getElem hlt]
            intro hc
            apply h49
            have hv : (s.val[(i:Nat)]).val = (49#u8 : Std.U8).val := by
              injection hc with h
            exact UScalar.val_eq_imp_iff.mpr hv
          have hiff : (∃ k : Nat, k < s.val.length ∧ (i : Nat) + 1 ≤ k ∧
                byteValAt s.val k = some 49) ↔
              (∃ k : Nat, k < s.val.length ∧ (i : Nat) ≤ k ∧ byteValAt s.val k = some 49) := by
            constructor
            · rintro ⟨k, hk1, hk2, hk3⟩
              exact ⟨k, hk1, by omega, hk3⟩
            · rintro ⟨k, hk1, hk2, hk3⟩
              rcases Nat.lt_or_ge (i : Nat) k with hlt' | hge'
              · exact ⟨k, hk1, by omega, hk3⟩
              · have hkeq : k = (i : Nat) := by omega
                exact absurd hk3 (by rw [hkeq]; exact hbyte_i)
          rw [decide_eq_decide.mpr hiff]
      · rw [show make_strings_equal_loop0 s c i
            = Aeneas.Std.loop (fun x => match x with
                | (s_has_one1, i1) => make_strings_equal_loop0.body s s_has_one1 i1) (c, i) from rfl,
            loop_step]
        have hnil : ¬ (i < Slice.len s) := by
          intro hcon
          exact hlt (by simpa [Slice.len] using hcon)
        simp only [make_strings_equal_loop0.body, if_neg hnil]
        have hnf : ¬ (∃ k : Nat, k < s.val.length ∧ (i : Nat) ≤ k ∧ byteValAt s.val k = some 49) := by
          rintro ⟨k, hk1, hk2, _⟩
          exact hlt (lt_of_le_of_lt hk2 hk1)
        rw [decide_eq_false hnf, Bool.or_false]
        simp only [bind_ok]
  exact key _ b i rfl

theorem loop1_char (target : Slice Std.U8) (b : Bool) (j : Std.Usize)
    (hlen : target.val.length < 2 ^ 32) :
    make_strings_equal_loop1 target b j =
      ok (b || decide (∃ k : Nat, k < target.val.length ∧ (j : Nat) ≤ k ∧
        byteValAt target.val k = some 49)) := by
  have key : ∀ m : Nat, ∀ (c : Bool), ∀ (j : Std.Usize), (target.val.length : Nat) - (j : Nat) = m →
      make_strings_equal_loop1 target c j =
        ok (c || decide (∃ k : Nat, k < target.val.length ∧ (j : Nat) ≤ k ∧
          byteValAt target.val k = some 49)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c j hj
      by_cases hlt : (j : Nat) < target.val.length
      · have hjlt : j < target.len := hlt
        have hbound : (j : Nat) + 1 < 2 ^ 32 := by
          have h : (j : Nat) < target.val.length := hlt
          omega
        have hadd : j + 1#usize = ok (⟨(j : Nat) + 1, usize_bound _ hbound⟩ : Std.Usize) :=
          usize_add_one j hbound
        have hidx : target.index_usize j = ok (target.val[(j:Nat)]) := index_usize_inrange target j hlt
        have hbody_eq : make_strings_equal_loop1 target c j
            = make_strings_equal_loop1 target
                (if target.val[(j:Nat)] = 49#u8 then true else c)
                (⟨(j : Nat) + 1, usize_bound _ hbound⟩ : Std.Usize) := by
          rw [show make_strings_equal_loop1 target c j
              = Aeneas.Std.loop (fun x => match x with
                  | (t_has_one1, j1) => make_strings_equal_loop1.body target t_has_one1 j1) (c, j) from rfl,
              loop_step]
          simp only [make_strings_equal_loop1.body, if_pos hjlt, hidx, hadd]
          simp only [bind_ok]
          split <;> simp only [bind_ok] <;> rfl
        have hmeasure : (target.val.length : Nat) - ((⟨(j : Nat) + 1, usize_bound _ hbound⟩ :
            Std.Usize) : Nat) < m := by
          show (target.val.length : Nat) - ((j : Nat) + 1) < m
          omega
        by_cases h49 : target.val[(j:Nat)] = 49#u8
        · rw [hbody_eq, if_pos h49]
          have hrec := ih _ hmeasure (true) _ rfl
          rw [hrec]
          have hex_exists : ∃ k : Nat, k < target.val.length ∧ (j : Nat) ≤ k ∧
              byteValAt target.val k = some 49 := by
            refine ⟨(j : Nat), ?_, le_refl _, ?_⟩
            · omega
            · show (target.val[(j:Nat)]?).map (fun b => b.val) = some 49
              rw [show target.val[(j:Nat)]? = some (target.val[(j:Nat)]) from
                List.getElem?_eq_getElem hlt, h49]
              rfl
          rw [decide_eq_true hex_exists, Bool.or_true]
          rfl
        · rw [hbody_eq, if_neg h49]
          have hrec := ih _ hmeasure c _ rfl
          have hnext : ((⟨(j : Nat) + 1, usize_bound _ hbound⟩ :
              Std.Usize) : Nat) = (j : Nat) + 1 := rfl
          rw [hnext] at hrec
          rw [hrec]
          have hbyte_j : byteValAt target.val (j : Nat) ≠ some 49 := by
            show (target.val[(j:Nat)]?).map (fun b => b.val) ≠ some 49
            rw [show target.val[(j:Nat)]? = some (target.val[(j:Nat)]) from
              List.getElem?_eq_getElem hlt]
            intro hc
            apply h49
            have hv : (target.val[(j:Nat)]).val = (49#u8 : Std.U8).val := by
              injection hc with h
            exact UScalar.val_eq_imp_iff.mpr hv
          have hiff : (∃ k : Nat, k < target.val.length ∧ (j : Nat) + 1 ≤ k ∧
                byteValAt target.val k = some 49) ↔
              (∃ k : Nat, k < target.val.length ∧ (j : Nat) ≤ k ∧ byteValAt target.val k = some 49) := by
            constructor
            · rintro ⟨k, hk1, hk2, hk3⟩
              exact ⟨k, hk1, by omega, hk3⟩
            · rintro ⟨k, hk1, hk2, hk3⟩
              rcases Nat.lt_or_ge (j : Nat) k with hlt' | hge'
              · exact ⟨k, hk1, by omega, hk3⟩
              · have hkeq : k = (j : Nat) := by omega
                exact absurd hk3 (by rw [hkeq]; exact hbyte_j)
          rw [decide_eq_decide.mpr hiff]
      · rw [show make_strings_equal_loop1 target c j
            = Aeneas.Std.loop (fun x => match x with
                | (t_has_one1, j1) => make_strings_equal_loop1.body target t_has_one1 j1) (c, j) from rfl,
            loop_step]
        have hnil : ¬ (j < Slice.len target) := by
          intro hcon
          exact hlt (by simpa [Slice.len] using hcon)
        simp only [make_strings_equal_loop1.body, if_neg hnil]
        have hnf : ¬ (∃ k : Nat, k < target.val.length ∧ (j : Nat) ≤ k ∧ byteValAt target.val k = some 49) := by
          rintro ⟨k, hk1, hk2, _⟩
          exact hlt (lt_of_le_of_lt hk2 hk1)
        rw [decide_eq_false hnf, Bool.or_false]
        simp only [bind_ok]
  exact key _ b j rfl

end MakeStringsEqualChar

/-- Injectivity of the `ok` constructor of the Aeneas `Result` monad. -/
theorem result_ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  exact Data.Coinductive.ret_inj.mp h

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
  intro hres
  -- length bounds (n ≤ 100000 < 2^32)
  have h32 : (2:Nat) ^ 32 = 4294967296 := by norm_num
  have hlen_s : s.val.length < 2 ^ 32 := by rw [← hns, h32]; omega
  have hlen_t : target.val.length < 2 ^ 32 := by rw [← hnt, h32]; omega
  -- evaluate the two loops
  have h0 : make_strings_equal_loop0 s false 0#usize =
      ok (decide (∃ k : Nat, k < s.val.length ∧ byteValAt s.val k = some 49)) := by
    rw [MakeStringsEqualChar.loop0_char s false 0#usize hlen_s]
    simp only [Bool.false_or]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨k, hk1, _, hk3⟩; exact ⟨k, hk1, hk3⟩
    · rintro ⟨k, hk1, hk3⟩; exact ⟨k, hk1, Nat.zero_le _, hk3⟩
  have h1 : make_strings_equal_loop1 target false 0#usize =
      ok (decide (∃ k : Nat, k < target.val.length ∧ byteValAt target.val k = some 49)) := by
    rw [MakeStringsEqualChar.loop1_char target false 0#usize hlen_t]
    simp only [Bool.false_or]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨k, hk1, _, hk3⟩; exact ⟨k, hk1, hk3⟩
    · rintro ⟨k, hk1, hk3⟩; exact ⟨k, hk1, Nat.zero_le _, hk3⟩
  -- the overall result
  have hval : make_strings_equal s target =
      ok (decide (∃ k : Nat, k < s.val.length ∧ byteValAt s.val k = some 49) =
           decide (∃ k : Nat, k < target.val.length ∧ byteValAt target.val k = some 49) : Bool) := by
    unfold make_strings_equal
    rw [h0, h1]
    simp only [bind_ok]
  -- from hres: the two decides differ
  rw [hval] at hres
  have hne : ¬ (decide (∃ k : Nat, k < s.val.length ∧ byteValAt s.val k = some 49) =
      decide (∃ k : Nat, k < target.val.length ∧ byteValAt target.val k = some 49)) := by
    have hobs := result_ok_inj hres
    simpa only [decide_eq_false_iff_not] using hobs
  set Ps := (∃ k : Nat, k < s.val.length ∧ byteValAt s.val k = some 49) with hPs
  set Pt := (∃ k : Nat, k < target.val.length ∧ byteValAt target.val k = some 49) with hPt
  -- Ps ↔ hasOneList s.val, Pt ↔ hasOneList target.val
  have hPs_equiv : Ps ↔ hasOneList s.val := Iff.rfl
  have hPt_equiv : Pt ↔ hasOneList target.val := Iff.rfl
  -- for a binary list, not having a one means all zeros
  have hzero_of : ∀ l : List Std.U8, isBinaryList l → (¬ hasOneList l → isAllZeroList l) := by
    intro l hbin hno
    intro b hb
    rcases hbin b hb with h48 | h49
    · exact h48
    · exfalso
      apply hno
      -- b ∈ l with b.val = 49 gives atOne at some index
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hb
      refine ⟨idx, hidx, ?_⟩
      show (l[idx]?).map (fun c => c.val) = some 49
      rw [show l[idx]? = some (l[idx]) from List.getElem?_eq_getElem hidx]
      rw [heq]
      show (some b).map (fun c => c.val) = some 49
      rw [Option.map_some]
      exact congrArg some h49
  -- exactly one of Ps, Pt holds
  have hcases : (Ps ∧ ¬ Pt) ∨ (Pt ∧ ¬ Ps) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨hpt, hsp⟩ := hcon
    -- in all cases decides equal, contradicting hres
    rcases Classical.em Ps with hp | hp
    · rcases Classical.em Pt with hq | hq
      · exact hne (by rw [decide_eq_true hp, decide_eq_true hq])
      · exact hq (hpt hp)
    · rcases Classical.em Pt with hq | hq
      · exact hp (hsp hq)
      · exact hne (by rw [decide_eq_false hp, decide_eq_false hq])
  rcases hcases with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · -- s has one, target all zero
    rw [xor_def]
    refine Or.inr ⟨⟨hzero_of target ht hq, hPs_equiv.mp hp⟩, ?_⟩
    intro ⟨_, htarget⟩
    exact hq (hPt_equiv.mp htarget)
  · -- target has one, s all zero
    rw [xor_def]
    refine Or.inl ⟨⟨hzero_of s.val hs hp, hPt_equiv.mp hq⟩, ?_⟩
    intro ⟨_, hsone⟩
    exact hp (hPs_equiv.mp hsone)

theorem spec_7_neg :
    ¬ (∀ {n : Nat} (s target : Slice Std.U8)
    (hns : n = s.val.length) (hnt : n = target.val.length)
    (hlo : 2 ≤ n) (hhi : n ≤ 100000)
    (hs : isBinaryList s.val) (ht : isBinaryList target.val), make_strings_equal s target = ok false →
      Xor (isAllZeroList s.val ∧ hasOneList target.val)
        (isAllZeroList target.val ∧ hasOneList s.val)) := by
  sorry

end AegisSpec.MakeStringsEqual
