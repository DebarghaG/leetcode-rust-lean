import Aegis.IsGoodArray.Code.Funs
import Aeneas

/-
Proof of `spec_9` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.Code.GcdHelper

/-! ## One-step equations for the Euclidean loop -/

open Aeneas Aeneas.Std Result
open Aegis.IsGoodArray

theorem gcd_i64_step (a b : Std.I64) (hb : b != 0#i64) :
    gcd_i64_loop a b = (do
      let r ← a % b
      gcd_i64_loop b r : Result Std.I64) := by
  unfold gcd_i64_loop
  rw [loop.eq_def]
  simp only [gcd_i64_loop.body, if_pos hb]
  simp

theorem gcd_i64_base (a : Std.I64) :
    gcd_i64_loop a (0#i64) = ok a := by
  unfold gcd_i64_loop
  rw [loop.eq_def]
  simp only [gcd_i64_loop.body]
  norm_num

/-! ## Pure truncated-mod Euclidean gcd on integers -/

/-- Pure Euclidean gcd on `Int` using truncated modulo (`tmod`), matching the
bit-vector `srem` used by `Std.I64`'s `%`. Defined on nonnegative inputs; the
loop only ever sees nonnegative values. -/
def igcd : Int → Int → Int := fun a b =>
  if b = 0 then a else igcd b (a.tmod b)
termination_by a b => Int.natAbs b
decreasing_by
  rename_i a b hb
  have h := Int.natAbs_tmod a b
  have hbpos : 0 < Int.natAbs b := Int.natAbs_pos.mpr hb
  rw [h]
  exact Nat.mod_lt _ hbpos

/-- Value of the truncated-mod Euclidean gcd for nonnegative inputs equals the
standard nonnegative gcd. -/
theorem igcd_eq_gcd_aux (n : Nat) :
    ∀ a b : Int, Int.natAbs b = n → 0 ≤ a → 0 ≤ b →
      igcd a b = (Int.gcd a b : Int) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hbn ha hb
    rw [igcd.eq_def]
    by_cases hb0 : b = 0
    · simp [hb0, Int.gcd_zero_right, Int.natAbs_of_nonneg ha]
    · simp only [hb0, if_false]
      have htmod : a.tmod b = a % b := by
        rw [Int.tmod_eq_emod]; simp [ha]
      have htnonneg : 0 ≤ a.tmod b := by
        rw [htmod]; exact Int.emod_nonneg a hb0
      have hlt : Int.natAbs (a.tmod b) < n := by
        rw [← hbn, Int.natAbs_tmod]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb0)
      have hkey := ih (Int.natAbs (a.tmod b)) hlt b (a.tmod b) rfl hb htnonneg
      rw [hkey]
      rw [htmod, Int.gcd_comm b (a % b), Int.gcd_emod a b]

theorem igcd_eq_gcd (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    igcd a b = (Int.gcd a b : Int) :=
  igcd_eq_gcd_aux (Int.natAbs b) a b rfl ha hb

/-! ## Mod value relation -/

/-- The value of `a % b` as an `Std.I64`, when `b ≠ 0`, is the truncated mod of
the underlying integer values. -/
theorem i64_mod_val (a b : Std.I64) (hb : b != 0#i64) :
    ∃ v : Std.I64, (a % b : Result Std.I64) = ok v ∧ v.val = a.val.tmod b.val := by
  have heq : (a % b : Result Std.I64) = Aeneas.Std.IScalar.rem a b := rfl
  rw [heq]
  unfold Aeneas.Std.IScalar.rem
  split
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    simp only [Aeneas.Std.IScalar.val]
    exact BitVec.toInt_srem a.bv b.bv
  · rename_i h
    exact absurd hb (by simp_all)

/-! ## Correctness of the I64 gcd loop -/

/-- For nonnegative inputs, the gcd loop returns the truncated integer gcd. -/
theorem gcd_i64_loop_val_aux (n : Nat) :
    ∀ a b : Std.I64, Int.natAbs b.val = n → 0 ≤ a.val → 0 ≤ b.val →
      ∃ w : Std.I64, gcd_i64_loop a b = ok w ∧ w.val = igcd a.val b.val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hbn ha hb
    by_cases hb0 : b = 0#i64
    · -- b = 0
      subst hb0
      rw [gcd_i64_base]
      refine ⟨a, rfl, ?_⟩
      have hc : ((0#i64 : Std.I64).val) = 0 := rfl
      rw [igcd.eq_def, if_pos hc]
    · -- b ≠ 0
      have hne : (b != 0#i64) = true := by simp [hb0]
      obtain ⟨v, hvmod, hvval⟩ := i64_mod_val a b hne
      have hstep : gcd_i64_loop a b = (do
          let r ← a % b
          gcd_i64_loop b r : Result Std.I64) := gcd_i64_step a b hne
      rw [hstep, hvmod]
      have hv_nonneg : 0 ≤ v.val := by
        rw [hvval]
        exact Int.tmod_nonneg b.val ha
      have hbne : b.val ≠ 0 := by
        intro hv
        apply hb0
        apply IScalar.val_eq_imp
        rw [hv]; rfl
      have hlt : Int.natAbs v.val < n := by
        rw [← hbn, hvval, Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr hbne)
      obtain ⟨w, hw, hwval⟩ := ih (Int.natAbs v.val) hlt b v rfl hb hv_nonneg
      rw [bind_ok]
      refine ⟨w, hw, ?_⟩
      rw [hwval, hvval]
      have htmod : a.val.tmod b.val = a.val % b.val := by
        rw [Int.tmod_eq_emod]; simp [ha]
      rw [htmod, igcd_eq_gcd b.val (a.val % b.val) hb (Int.emod_nonneg a.val hbne),
          igcd_eq_gcd a.val b.val ha hb, Int.gcd_comm b.val (a.val % b.val),
          Int.gcd_emod a.val b.val]

theorem gcd_i64_loop_val (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    ∃ w : Std.I64, gcd_i64_loop a b = ok w ∧ w.val = igcd a.val b.val :=
  gcd_i64_loop_val_aux (Int.natAbs b.val) a b rfl ha hb

end -- Aegis.IsGoodArray.Code.GcdHelper

section -- inlined from Aegis.IsGoodArray.Code.GoodTest

/-! ## Pure "good array" test matching the loop semantics -/

open Aeneas Aeneas.Std Result
open Aegis.IsGoodArray

/-- Pure recursive test processing the list cumulatively with the running gcd.
Matches one iteration of `is_good_array_loop` per list element. -/
def goodFrom (g : Int) : List Int → Bool
  | [] => decide (g = 1)
  | x :: xs =>
      let g1 : Int := (Int.gcd g x : Int)
      if g1 = 1 then true else goodFrom g1 xs
termination_by l => l.length
decreasing_by
  simp_wf

/-! ## Bridge between slice operations and the list model -/

/-- Value of `Slice.index_usize nums i` when `i` is in range. -/
theorem index_usize_eq_getD (nums : Slice Std.I64) (i : Std.Usize)
    (h : (i:ℕ) < nums.val.length) :
    (Slice.index_usize nums i) = ok (nums.val.getD (i:ℕ) (0#i64 : Std.I64)) := by
  unfold Slice.index_usize
  cases hres : nums.val[(i:ℕ)]? with
  | none =>
    exfalso
    have hne : nums.val[(i:ℕ)]? ≠ none := by
      rw [List.getElem?_eq_getElem (l := nums.val) (i := (i:ℕ)) (h := h)]
      simp
    exact hne hres
  | some x =>
    simp only [hres]
    congr 1
    have hget : nums.val.getD (i:ℕ) (0#i64 : Std.I64) = nums.val[(i:ℕ)] :=
      List.getD_eq_getElem _ _ h
    rw [hget]
    rw [List.getElem?_eq_getElem (l := nums.val) (i := (i:ℕ)) (h := h)] at hres
    exact (Option.some.injEq _ _ ▸ hres).symm

/-- `Slice.len` as a natural number equals the underlying list length. -/
theorem slice_len_eq (nums : Slice Std.I64) :
    (Slice.len nums : ℕ) = nums.val.length := rfl

/-! ## Characterization of the loop -/

/-- Adding `1` to a `Usize` in the Result monad yields the successor value,
provided the increment does not wrap around `2 ^ numBits`. -/
theorem add_one_eq (i : Std.Usize) (hw : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    ∃ v : Std.Usize, i + 1#usize = ok v ∧ v.val = i.val + 1 := by
  have h1 : (↑(1#usize) : ℕ) = 1 := rfl
  have hb : UScalar.check_bounds Std.UScalarTy.Usize (i.val + ↑(1#usize)) = true := by
    unfold UScalar.check_bounds
    show decide (i.val + ↑(1#usize) < 2 ^ (Std.UScalarTy.Usize).numBits) = true
    rw [h1]; exact decide_eq_true_eq.mpr hw
  refine ⟨⟨i.val + 1, hw⟩, ?_, rfl⟩
  · show UScalar.add i (1#usize) = ok _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    rw [dif_pos hb]
    rfl

/-- The gcd loop computes `goodFrom` over the suffix of the array starting at `i`. -/
theorem is_good_array_loop_eq_aux (n : Nat) :
    ∀ (nums : Slice Std.I64) (i : Std.Usize) (g : Std.I64)
      (hg : 0 ≤ g.val) (hvals : ∀ x ∈ nums.val, 0 ≤ x.val)
      (hlen_lt : (Slice.len nums : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits),
      (Slice.len nums : ℕ) - (i:ℕ) = n →
      is_good_array_loop nums g i =
        ok (goodFrom g.val ((nums.val.map (fun x => x.val)).drop (i:ℕ))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nums i g hg hvals hlen_lt hn
    -- unfold one iteration of the loop
    have hbody := loop.eq_def
      (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g, i)
    show is_good_array_loop nums g i = _
    rw [show is_good_array_loop nums g i =
        loop (fun (p : Std.I64 × Std.Usize) => is_good_array_loop.body nums p.1 p.2) (g, i)
        from rfl, hbody]
    simp only [is_good_array_loop.body]
    by_cases hilt : (i:ℕ) < (Slice.len nums : ℕ)
    · -- i < len: step case
      have hcond : (i < Slice.len nums) := hilt
      rw [if_pos hcond]
      -- reduce index_usize bind (in range)
      have hidx : (Slice.index_usize nums i) = ok (nums.val.getD (i:ℕ) (0#i64 : Std.I64)) :=
        index_usize_eq_getD nums i hilt
      rw [hidx, Std.pure_bind]
      -- now bind gcd_i64 on the ok value
      set v : Std.I64 := nums.val.getD (i:ℕ) (0#i64 : Std.I64) with hv
      -- v is the i-th element, hence nonneg
      have hv_eq : v = nums.val[(i:ℕ)] := by
        rw [hv]
        exact (List.getElem_eq_getD (h := hilt) (0#i64 : Std.I64)).symm
      have hv_mem : v ∈ nums.val := by
        rw [hv_eq]; exact List.getElem_mem hilt
      have hv_nonneg : 0 ≤ v.val := hvals v hv_mem
      -- gcd computation
      obtain ⟨w, hwgcd, hwval⟩ := gcd_i64_loop_val g v hg hv_nonneg
      rw [show gcd_i64 g v = gcd_i64_loop g v from rfl, hwgcd, Std.pure_bind]
      -- drop i of the mapped list peels off v.val
      have hlen_map : (i:ℕ) < (nums.val.map (fun x => x.val)).length := by
        rw [List.length_map]; exact hilt
      have hhead : (nums.val.map (fun x => x.val))[(i:ℕ)] = v.val := by
        rw [List.getElem_map, hv_eq]; rfl
      have hdrop_cons : (nums.val.map (fun x => x.val)).drop (i:ℕ)
          = v.val :: (nums.val.map (fun x => x.val)).drop ((i:ℕ) + 1) := by
        rw [List.drop_eq_getElem_cons hlen_map, hhead]
      rw [hdrop_cons]
      -- goodFrom g.val (v.val :: xs)
      simp only [goodFrom]
      -- relate w.val with Int.gcd
      have hgw : w.val = (Int.gcd g.val v.val : Int) := by
        rw [hwval, igcd_eq_gcd g.val v.val hg hv_nonneg]
      by_cases hw1 : w = 1#i64
      · -- gcd became 1: loop returns true
        rw [if_pos hw1]
        -- w = 1 means Int.gcd g.val v.val = 1
        have hgcd1 : (Int.gcd g.val v.val : Int) = 1 := by rw [← hgw, hw1]; rfl
        -- reduce the outer bind-of-ok
        rw [Std.pure_bind]
        -- RHS goodFrom reduces its if to true
        rw [if_pos hgcd1]
      · -- recurse
        rw [if_neg hw1]
        have hw_nonneg : 0 ≤ w.val := by
          rw [hgw]; exact Int.natCast_nonneg _
        -- the RHS if-condition is false: Int.gcd g v = w.val ≠ 1
        have hgcdne : ¬ ((Int.gcd g.val v.val : Int) = 1) := by
          intro h
          apply hw1
          apply IScalar.val_eq_imp
          rw [hgw, h]; rfl
        rw [if_neg hgcdne]
        -- no wraparound: i.val < len < 2^numBits
        obtain ⟨i3, hi3eq, hi3val⟩ := add_one_eq i (by omega)
        -- reduce the inner bind on i + 1#usize, then the outer bind-of-ok and match
        rw [hi3eq, Std.pure_bind]
        -- the outer bind on `ok (cont (w,i3))` reduces to the loop body applied to (w,i3)
        have hi3_lt : (Slice.len nums : ℕ) - (i3:ℕ) < n := by
          have : (i3:ℕ) = (i:ℕ) + 1 := hi3val
          omega
        have key := ih ((Slice.len nums : ℕ) - (i3:ℕ)) hi3_lt nums i3 w hw_nonneg hvals hlen_lt rfl
        -- key : is_good_array_loop nums w i3 = ok (goodFrom w.val (drop i3 (map)))
        -- reduce the outer bind-of-ok on the LHS
        simp only [Std.pure_bind]
        -- now LHS is loop body (w,i3) (= is_good_array_loop nums w i3); fix RHS to match key
        rw [← hgw, ← hi3val]
        exact key
    · -- i ≥ len: base case
      have hcond : ¬ (i < Slice.len nums) := hilt
      rw [if_neg hcond]
      -- drop i (map) = [] since i ≥ length
      have hdrop : (nums.val.map (fun x => x.val)).drop (i:ℕ) = [] := by
        apply List.drop_eq_nil_of_le
        rw [List.length_map, ← slice_len_eq]
        exact not_lt.mp hilt
      rw [hdrop, Std.pure_bind]
      -- reduce the match on done, then compare
      show ok (decide (g = 1#i64)) = ok (goodFrom g.val [])
      rw [goodFrom]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro h; subst h; rfl
      · intro h; apply IScalar.val_eq_imp; rw [h]; rfl

theorem is_good_array_loop_eq (nums : Slice Std.I64) (i : Std.Usize) (g : Std.I64)
    (hg : 0 ≤ g.val) (hvals : ∀ x ∈ nums.val, 0 ≤ x.val)
    (hlen_lt : (Slice.len nums : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits) :
    is_good_array_loop nums g i =
      ok (goodFrom g.val ((nums.val.map (fun x => x.val)).drop (i:ℕ))) :=
  is_good_array_loop_eq_aux ((Slice.len nums : ℕ) - (i:ℕ)) nums i g hg hvals hlen_lt rfl

/-- Unfolding `goodFrom` on a cons list. -/
theorem goodFrom_cons (g0 : Int) (x : Int) (L : List Int) :
    goodFrom g0 (x :: L) =
      (if (Int.gcd g0 x : Int) = 1 then true
        else goodFrom (Int.gcd g0 x) L) := by
  rw [goodFrom]

/-- A running gcd of `1` stays `1`, so `goodFrom 1 L = true` for every list. -/
theorem goodFrom_one_true (L : List Int) : goodFrom (1 : Int) L = true := by
  induction L with
  | nil => rw [goodFrom]; decide
  | cons x xs ih =>
    rw [goodFrom_cons]
    have : (Int.gcd (1 : Int) x : Int) = 1 := by simp [Int.gcd_one_left]
    rw [if_pos this]

/-- Appending one more element to the list preserves a `true` result of `goodFrom`,
since a running gcd that has already reached `1` stays at `1`. -/
theorem goodFrom_append (g0 : Int) (L : List Int) (k : Int)
    (h : goodFrom g0 L = true) : goodFrom g0 (L ++ [k]) = true := by
  induction L generalizing g0 with
  | nil =>
    -- goodFrom g0 [] = decide (g0 = 1) = true ⇒ g0 = 1
    have hg0 : g0 = 1 := by
      have hdec : decide (g0 = 1) = true := by rw [← goodFrom]; exact h
      exact decide_eq_true_eq.mp hdec
    simp only [List.nil_append, goodFrom, hg0]
    simp
  | cons x xs ih =>
    by_cases hx : (Int.gcd g0 x : Int) = 1
    · -- gcd became 1: result is true directly
      rw [List.cons_append, goodFrom_cons, if_pos hx]
    · -- gcd ≠ 1: recurse on the tail using hypothesis
      have hstep : goodFrom ((Int.gcd g0 x : Int)) xs = true := by
        have hh := h
        conv_lhs at hh => rw [goodFrom]
        rw [if_neg hx] at hh
        exact hh
      rw [List.cons_append, goodFrom_cons, if_neg hx]
      exact ih (Int.gcd g0 x : Int) hstep

/-! ## List extensionality helper -/

/-- A list `M` whose length is one more than `L`, agreeing with `L` on all entries
below `L.length` and ending with value `k`, is exactly `L ++ [k]`. -/
theorem list_append_last_eq (L M : List Int) (k : Int)
    (hlen : M.length = L.length + 1)
    (hpre : ∀ i, i < L.length → M.getD i 0 = L.getD i 0)
    (hlast : M.getD L.length 0 = k) :
    M = L ++ [k] := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    -- h1 : i < M.length, h2 : i < (L ++ [k]).length
    have hiM : i < M.length := h1
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by rwa [hlen] at hiM) with hlt | heq
    · -- i < L.length
      have hiL : i < L.length := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at h2
        omega
      have hM : M[i] = M.getD i 0 := List.getElem_eq_getD (h := h1) (0:Int)
      have hL : L[i] = L.getD i 0 := List.getElem_eq_getD (h := hiL) (0:Int)
      have hLK : (L ++ [k])[i]'h2 = L[i]'hiL := by
        rw [List.getElem_append_left hiL]
      rw [hLK, hM, hpre i hiL, ← hL]
    · -- i = L.length
      have hM : M[i] = M.getD i 0 := List.getElem_eq_getD (h := h1) (0:Int)
      have hLK : (L ++ [k])[i]'h2 = k := by
        rw [List.getElem_append_right (by omega)]
        simp
      rw [hLK, hM, heq, hlast]

/-- Any length bounded by `100000` is strictly below `2 ^ numBits`, since the
platform word size is at least `32`. -/
theorem len_lt_two_pow_numBits (n : Nat) (hn : n ≤ 100000) :
    n < 2 ^ (Std.UScalarTy.Usize).numBits := by
  have hb : (Std.UScalarTy.Usize).numBits = System.Platform.numBits := rfl
  rw [hb]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num <;> omega

/-! ## Top-level characterization -/

/-- `2 ^ numBits` is strictly larger than any `Usize` value, so the no-wraparound
condition in the loop is automatically satisfied for in-range indices. -/
theorem two_pow_numBits_gt (n : Nat) (hn : n < (Std.UScalarTy.Usize).numBits) :
    n < 2 ^ (Std.UScalarTy.Usize).numBits := by
  have h1 : (Std.UScalarTy.Usize).numBits ≤ 2 ^ (Std.UScalarTy.Usize).numBits :=
    Nat.le_of_lt (Nat.lt_two_pow_self)
  omega

/-- Characterization of `is_good_array` on a nonempty array: it returns `ok true`
iff the running gcd over the whole list (starting from the first element) is `1`. -/
theorem is_good_array_eq (nums : Slice Std.I64)
    (hg : 0 ≤ (nums.val.getD 0 (0#i64 : Std.I64)).val)
    (hvals : ∀ x ∈ nums.val, 0 ≤ x.val)
    (hlen_pos : 1 ≤ (Slice.len nums : ℕ))
    (hlen_lt : (Slice.len nums : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits) :
    is_good_array nums =
      ok (goodFrom (nums.val.getD 0 (0#i64 : Std.I64)).val
        ((nums.val.map (fun x => x.val)).drop 1)) := by
  unfold is_good_array
  -- the length is nonzero
  have hne : ¬ (Slice.len nums = 0#usize) := by
    intro h0
    have : (Slice.len nums : ℕ) = 0 := by rw [h0]; rfl
    omega
  rw [if_neg hne]
  -- reduce the index_usize bind at index 0
  have hidx : (Slice.index_usize nums 0#usize)
      = ok (nums.val.getD 0 (0#i64 : Std.I64)) := by
    apply index_usize_eq_getD
    show (0:ℕ) < nums.val.length
    have : (Slice.len nums : ℕ) = nums.val.length := slice_len_eq nums
    omega
  rw [hidx, Std.pure_bind]
  -- apply the loop characterization with i = 1#usize
  have hloop := is_good_array_loop_eq nums (1#usize) (nums.val.getD 0 (0#i64 : Std.I64))
    hg hvals hlen_lt
  rw [hloop]
  -- the drop amount: (1#usize).val = 1
  congr 1

end -- Aegis.IsGoodArray.Code.GoodTest

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)

  namespace AegisSpec.IsGoodArray

  def contents (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

  def DvdAll (d : Int) (l : List Int) : Prop := ∀ x ∈ l, d ∣ x

  def IsGCDAll (g : Int) (l : List Int) : Prop :=
    0 < g ∧ DvdAll g l ∧ ∀ d : Int, 0 < d → DvdAll d l → d ∣ g

  def IsGCD2 (g : Int) (x y : Int) : Prop := IsGCDAll g [x, y]

  def IsPrimeInt (p : Int) : Prop := 1 < p ∧ ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p

  def nth (l : List Int) (i : Nat) : Int := l.getD i 0

  def dot : List Int → List Int → Int
    | [], _ => 0
    | _ :: _, [] => 0
    | x :: xs, y :: ys => x * y + dot xs ys

  /-- Let g be the greatest positive integer that divides nums[i] for every i with 0 <= i < len(nums). For every nums satisfying the preconditions, the function returns a result r and r = true if and only if g = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_1 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums)) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r ∧ (r = true ↔ IsGCDAll 1 (contents nums))) := by
    sorry

  /-- For every nums satisfying the preconditions, the function returns a result r; it does not fail, panic, or overflow.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_2 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∃ r : Bool, is_good_array nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∃ r : Bool, is_good_array nums = ok r) := by
    sorry

  /-- For every nums satisfying the preconditions, whenever the function returns true, there exist integers c_0, c_1, ..., c_{len(nums)-1} such that sum_{i=0}^{len(nums)-1} c_i * nums[i] = 1.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_3 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ cs : List Int, cs.length = (contents nums).length ∧
          dot cs (contents nums) = 1 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ cs : List Int, cs.length = (contents nums).length ∧
            dot cs (contents nums) = 1) := by
    sorry

  /-- For every nums satisfying the preconditions, if there exists an integer d with d > 1 such that d divides nums[i] for every i with 0 <= i < len(nums), then the function returns false.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_4 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = false := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hd : ∃ d : Int, 1 < d ∧ DvdAll d (contents nums)), ∃ r : Bool, is_good_array nums = ok r ∧ r = false) := by
    sorry

  /-- For every nums satisfying the preconditions and every i with 0 <= i < len(nums), if nums[i] = 1, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_5 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i : Nat) (hi : i < (contents nums).length) (h1 : nth (contents nums) i = 1), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every i, j with 0 <= i < len(nums), 0 <= j < len(nums), and i != j, if gcd(nums[i], nums[j]) = 1, where gcd(x, y) is the greatest positive integer dividing both x and y, then the function returns true.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_6 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)) :
      ∃ r : Bool, is_good_array nums = ok r ∧ r = true := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hgcd : IsGCD2 1 (nth (contents nums) i) (nth (contents nums) j)), ∃ r : Bool, is_good_array nums = ok r ∧ r = true) := by
    sorry

  /-- For every nums satisfying the preconditions and every bijection p from {0, ..., len(nums)-1} to itself, let ys be the array with len(ys) = len(nums) and ys[k] = nums[p(k)] for every k with 0 <= k < len(nums). Then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_7 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : (contents ys).length = (contents nums).length)
      (p : Nat → Nat)
      (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
      (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
      (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : (contents ys).length = (contents nums).length)
        (p : Nat → Nat)
        (hp_lt : ∀ a, a < (contents nums).length → p a < (contents nums).length)
        (hp_inj : ∀ a b, a < (contents nums).length → b < (contents nums).length → p a = p b → a = b)
        (hys : ∀ k, k < (contents nums).length → nth (contents ys) k = nth (contents nums) (p k)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, every value v, and every pair of distinct indices i, j with nums[i] = v and nums[j] = v, let xs be the array obtained from nums by deleting the element at index j: len(xs) = len(nums)-1, xs[k] = nums[k] for 0 <= k < j, and xs[k] = nums[k+1] for j <= k < len(xs). Then whenever the function returns results r on nums and r' on xs, r = r'.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_8 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (v : Int) (i j : Nat)
      (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
      (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
      (hxs_len : (contents xs).length = (contents nums).length - 1)
      (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
      (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
        nth (contents xs) k = nth (contents nums) (k + 1)) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r' := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (v : Int) (i j : Nat)
        (hi : i < (contents nums).length) (hj : j < (contents nums).length) (hij : i ≠ j)
        (hvi : nth (contents nums) i = v) (hvj : nth (contents nums) j = v)
        (hxs_len : (contents xs).length = (contents nums).length - 1)
        (hxs_left : ∀ k, k < j → nth (contents xs) k = nth (contents nums) k)
        (hxs_right : ∀ k, j ≤ k → k < (contents xs).length →
          nth (contents xs) k = nth (contents nums) (k + 1)), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array xs = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions with len(nums) < 100000, and every integer k with 1 <= k <= 1000000000, if the function returns true on nums, then the function returns true on the array nums' of length len(nums)+1 with nums'[i] = nums[i] for 0 <= i < len(nums) and nums'[len(nums)] = k.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_9 (nums nums' : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hlen_lt : (contents nums).length < 100000)
      (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
      (h'len : (contents nums').length = (contents nums).length + 1)
      (h'prefix : ∀ i, i < (contents nums).length →
        nth (contents nums') i = nth (contents nums) i)
      (h'last : nth (contents nums') (contents nums).length = k) :
      ∀ r : Bool, is_good_array nums = ok r → r = true →
        ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true := by
    intro r hr hrt
    refine ⟨true, ?_, rfl⟩
    -- abbreviations
    have hlenN : (Slice.len nums : ℕ) = (contents nums).length := by
      rw [slice_len_eq nums, contents, List.length_map]
    have hlenN' : (Slice.len nums' : ℕ) = (contents nums').length := by
      rw [slice_len_eq nums', contents, List.length_map]
    -- lengths in range
    have hpos : 1 ≤ (Slice.len nums : ℕ) := by rw [hlenN]; exact hlen
    have hmax : (Slice.len nums : ℕ) ≤ 100000 := by rw [hlenN]; exact hlen_max
    have hpos' : 1 ≤ (Slice.len nums' : ℕ) := by
      rw [hlenN', h'len]; omega
    -- element ranges for nums
    have hvals_nums : ∀ x ∈ nums.val, 0 ≤ x.val := by
      intro x hx
      have : x.val ∈ contents nums := by
        rw [contents]; exact List.mem_map_of_mem hx
      have := (hrange x.val this).1
      omega
    -- first element of nums is in range, hence nonneg
    have hfirst_mem : nums.val.getD 0 (0#i64 : Std.I64) ∈ nums.val := by
      have h0 : (0:ℕ) < nums.val.length := by rw [← slice_len_eq nums]; exact hpos
      rw [List.getD_eq_getElem _ _ h0]
      exact List.getElem_mem h0
    have hg_nums : 0 ≤ (nums.val.getD 0 (0#i64 : Std.I64)).val := by
      have := hvals_nums _ hfirst_mem
      omega
    -- no wraparound for nums
    have hlt_nums : (Slice.len nums : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits :=
      len_lt_two_pow_numBits _ hmax
    -- characterize is_good_array on nums
    have hgood_nums := is_good_array_eq nums hg_nums hvals_nums hpos hlt_nums
    -- from hr : is_good_array nums = ok r and hrt : r = true
    have hgood_nums' : goodFrom (nums.val.getD 0 (0#i64 : Std.I64)).val
        ((contents nums).drop 1) = true := by
      have : is_good_array nums = ok (goodFrom (nums.val.getD 0 (0#i64 : Std.I64)).val
          ((contents nums).drop 1)) := hgood_nums
      rw [hr, hrt] at this
      simpa using this
    -- relate contents nums' with contents nums ++ [k]
    have happ : contents nums' = contents nums ++ [k] := by
      apply list_append_last_eq
      · rw [h'len]
      · intro i hi
        exact h'prefix i hi
      · exact h'last
    -- the drop-1 of nums' equals drop-1 of nums ++ [k]
    have hdrop : (contents nums').drop 1 = (contents nums).drop 1 ++ [k] := by
      rw [happ]
      exact List.drop_append_of_le_length hlen
    -- first element of nums' equals first element of nums
    have hfirst' : (nums'.val.getD 0 (0#i64 : Std.I64)).val
        = (nums.val.getD 0 (0#i64 : Std.I64)).val := by
      -- use h'prefix at 0
      have h0 : (0:ℕ) < (contents nums).length := hlen
      have hpref := h'prefix 0 h0
      -- nth (contents X) 0 = (X.val.getD 0 0).val
      have key1 : nth (contents nums') 0 = (nums'.val.getD 0 (0#i64 : Std.I64)).val := by
        unfold nth contents
        have h0' : (0:ℕ) < nums'.val.length := by rw [← slice_len_eq nums']; exact hpos'
        have hm : (0:ℕ) < (nums'.val.map (fun x => x.val)).length := by
          rw [List.length_map]; exact h0'
        rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ h0',
          List.getElem_map]
      have key2 : nth (contents nums) 0 = (nums.val.getD 0 (0#i64 : Std.I64)).val := by
        unfold nth contents
        have h0'' : (0:ℕ) < nums.val.length := by rw [← slice_len_eq nums]; exact hpos
        have hm : (0:ℕ) < (nums.val.map (fun x => x.val)).length := by
          rw [List.length_map]; exact h0''
        rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ h0'',
          List.getElem_map]
      rw [key1, key2] at hpref
      exact hpref
    -- element ranges for nums'
    have hvals_nums' : ∀ x ∈ nums'.val, 0 ≤ x.val := by
      intro x hx
      have hmem : x.val ∈ contents nums' := by
        rw [contents]; exact List.mem_map_of_mem hx
      -- contents nums' = contents nums ++ [k], both have positive elements
      rcases List.mem_append.mp (by rw [happ] at hmem; exact hmem) with hin | hk
      · have := (hrange x.val hin).1; omega
      · have : x.val = k := by simpa using hk
        omega
    -- first element of nums' nonneg
    have hfirst_mem' : nums'.val.getD 0 (0#i64 : Std.I64) ∈ nums'.val := by
      have h0 : (0:ℕ) < nums'.val.length := by rw [← slice_len_eq nums']; exact hpos'
      rw [List.getD_eq_getElem _ _ h0]
      exact List.getElem_mem h0
    have hg_nums' : 0 ≤ (nums'.val.getD 0 (0#i64 : Std.I64)).val := by
      have := hvals_nums' _ hfirst_mem'
      omega
    have hmax' : (Slice.len nums' : ℕ) ≤ 100000 := by
      rw [hlenN', h'len]; omega
    have hlt_nums' : (Slice.len nums' : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits :=
      len_lt_two_pow_numBits _ hmax'
    -- characterize is_good_array on nums'
    have hgood_nums'' := is_good_array_eq nums' hg_nums' hvals_nums' hpos' hlt_nums'
    -- conclude
    have hgood_target : goodFrom (nums'.val.getD 0 (0#i64 : Std.I64)).val
        ((contents nums').drop 1) = true := by
      rw [hfirst', hdrop]
      exact goodFrom_append _ _ _ hgood_nums'
    rw [hgood_nums'']
    exact congrArg ok hgood_target

  theorem spec_9_neg :
      ¬ (∀ (nums nums' : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hlen_lt : (contents nums).length < 100000)
        (k : Int) (hk_low : 1 ≤ k) (hk_high : k ≤ 1000000000)
        (h'len : (contents nums').length = (contents nums).length + 1)
        (h'prefix : ∀ i, i < (contents nums).length →
          nth (contents nums') i = nth (contents nums) i)
        (h'last : nth (contents nums') (contents nums).length = k), ∀ r : Bool, is_good_array nums = ok r → r = true →
          ∃ r' : Bool, is_good_array nums' = ok r' ∧ r' = true) := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then for every nonempty subsequence xs of nums, the function returns false on xs. Here a nonempty subsequence is defined by indices i_0 < i_1 < ... < i_{m-1} with m >= 1 and 0 <= i_0 <= i_{m-1} < len(nums), and xs[k] = nums[i_k] for 0 <= k < m.
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_10 (nums xs : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
      (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
      (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
      (hxs_len : (contents xs).length = m)
      (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums xs : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (m : Nat) (hm : 1 ≤ m) (idx : Nat → Nat)
        (hidx_mono : ∀ a b, a < m → b < m → a < b → idx a < idx b)
        (hidx_bound : ∀ a, a < m → idx a < (contents nums).length)
        (hxs_len : (contents xs).length = m)
        (hxs : ∀ a, a < m → nth (contents xs) a = nth (contents nums) (idx a)), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ r' : Bool, is_good_array xs = ok r' ∧ r' = false) := by
    sorry

  /-- For every two arrays nums and ys satisfying the preconditions, let g be the greatest positive integer dividing every element of nums, and let h be the greatest positive integer dividing every element of ys. If g = h, then whenever the function returns results r on nums and r' on ys, r = r'.
    Preconditions: nums and ys are slices of 64-bit integers with 1 <= len(nums) <= 100000 and 1 <= len(ys) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000, and for every i with 0 <= i < len(ys), 1 <= ys[i] <= 1000000000. -/
  theorem spec_11 (nums ys : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
      (hys_len : 1 ≤ (contents ys).length)
      (hys_len_max : (contents ys).length ≤ 100000)
      (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
      (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
      (hgh : g = h) :
      ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r' := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (nums ys : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000)
        (hys_len : 1 ≤ (contents ys).length)
        (hys_len_max : (contents ys).length ≤ 100000)
        (hys_range : ∀ y ∈ contents ys, 1 ≤ y ∧ y ≤ 1000000000)
        (g h : Int) (hg : IsGCDAll g (contents nums)) (hh : IsGCDAll h (contents ys))
        (hgh : g = h), ∀ r r' : Bool, is_good_array nums = ok r → is_good_array ys = ok r' → r = r') := by
    sorry

  /-- For every nums satisfying the preconditions, if the function returns false on nums, then there exists a prime p, meaning an integer p > 1 whose only positive divisors are 1 and p, such that p divides nums[i] for every i with 0 <= i < len(nums).
    Preconditions: nums is a slice of 64-bit integers with 1 <= len(nums) <= 100000, and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 1000000000. -/
  theorem spec_12 (nums : Slice Std.I64)
      (hlen : 1 ≤ (contents nums).length)
      (hlen_max : (contents nums).length ≤ 100000)
      (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000) :
      ∀ r : Bool, is_good_array nums = ok r → r = false →
        ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (nums : Slice Std.I64)
        (hlen : 1 ≤ (contents nums).length)
        (hlen_max : (contents nums).length ≤ 100000)
        (hrange : ∀ x ∈ contents nums, 1 ≤ x ∧ x ≤ 1000000000), ∀ r : Bool, is_good_array nums = ok r → r = false →
          ∃ p : Int, IsPrimeInt p ∧ DvdAll p (contents nums)) := by
    sorry

  end AegisSpec.IsGoodArray
