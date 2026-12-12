import Aegis.IsGoodArray.Code.Funs
import Aeneas

/-
Proof of `spec_1` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.SpecHelpers

/-!
Helper lemmas for spec_1 of Aegis.IsGoodArray.is_good_array.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsGoodArray



namespace AegisDev.IsGoodArray

/-- One-step unfolding of the Aeneas `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (s : α) :
    loop body s =
      (do let r ← body s
          match r with
          | cont x => loop body x
          | done x => ok x) := by
  conv_lhs => unfold loop
  rfl

/-- Mod on I64 always succeeds and returns the signed remainder of vals. -/
theorem i64_mod_eq (a b : Std.I64) (hb : b != 0#i64) :
    a % b = ok ((⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64)) := by
  show a.rem b = _
  unfold Aeneas.Std.IScalar.rem
  split
  · rfl
  · rename_i h
    exact absurd hb (by simpa using h)

/-- The val of the mod result equals the Euclidean modulus of vals (for nonneg a). -/
theorem i64_mod_val (a b : Std.I64) (ha : 0 ≤ a.val) :
    ((⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64)).val = a.val % b.val := by
  simp only [Aeneas.Std.IScalar.val]
  rw [BitVec.toInt_srem]
  exact Int.tmod_eq_emod_of_nonneg ha

/-- One step of the gcd loop when `b ≠ 0`, continuing with the modulus value `m`. -/
theorem gcd_i64_step_ne (a b m : Std.I64) (hb : b != 0#i64) (hm : a % b = ok m) :
    gcd_i64_loop a b = gcd_i64_loop b m := by
  rw [gcd_i64_loop.eq_def, loop_step]
  show gcd_i64_loop.body a b >>= _ = _
  unfold gcd_i64_loop.body
  rw [if_pos hb]
  rw [show (do let r ← a % b; ok (cont (b, r)) :
      Result (ControlFlow (Std.I64 × Std.I64) Std.I64)) = ok (cont (b, m)) from by
        rw [hm]; exact bind_tc_ok m (fun r => ok (cont (b, r)))]
  rw [bind_tc_ok]
  rfl

/-- Termination step of the gcd loop when `b = 0`. -/
theorem gcd_i64_step_eq (a b : Std.I64) (hb : b = 0#i64) :
    gcd_i64_loop a b = ok a := by
  rw [gcd_i64_loop.eq_def, loop_step]
  show gcd_i64_loop.body a b >>= _ = _
  unfold gcd_i64_loop.body
  rw [if_neg (by simp [hb])]
  rw [bind_tc_ok]

/-- A nonnegative I64 value has signed-absolute-value below `2^63`. -/
theorem i64_natAbs_lt_of_nonneg (x : Std.I64) (hx : 0 ≤ x.val) :
    x.val.natAbs < 2^63 := by
  have hpos : 2 * x.bv.toNat < 2^64 := by
    rw [← BitVec.toInt_pos_iff]; exact hx
  have hvaleq : x.val = (x.bv.toNat : ℤ) := by
    show x.bv.toInt = (x.bv.toNat : ℤ); exact BitVec.toInt_eq_toNat_of_lt hpos
  have hnatAbs : x.val.natAbs = x.bv.toNat := by
    rw [hvaleq]; simp
  rw [hnatAbs]
  omega

/-- Adding `1` to a `Usize` whose value plus one stays below `2^64` yields `ok`
    of the successor value. -/
theorem uscalar_add_one_eq (i : Std.Usize)
    (hlt : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize)
      = ok (⟨⟨(i : ℕ) + 1, hlt⟩⟩ : Std.Usize) := by
  show UScalar.tryMk Std.UScalarTy.Usize ((i : ℕ) + 1) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds Std.UScalarTy.Usize ((i : ℕ) + 1) = true := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]
    exact hlt
  simp only [hb, dif_pos, Option.bind_some]
  rfl

/-- The value of an I64 built from a natural number `n < 2^63` is `n`. -/
theorem i64_val_natCast (n : ℕ) (hn : n < 2^63) :
    ((⟨n⟩ : IScalar IScalarTy.I64)).val = (n : Int) := by
  simp only [IScalar.val, BitVec.natCast_eq_ofNat]
  rw [BitVec.toInt_ofNat', IScalarTy.I64_numBits_eq]
  have hn' : (n : Int) < 2^63 := by exact_mod_cast hn
  rw [Int.bmod_eq_of_le]
  · omega
  · push_cast; omega

/-- The gcd loop computes the integer gcd of the vals (for nonneg inputs). -/
theorem gcd_i64_spec (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val) :
    gcd_i64_loop a b = ok (⟨Int.gcd a.val b.val⟩ : IScalar IScalarTy.I64) := by
  -- strong induction on the second argument's value
  suffices H : ∀ n : Nat, ∀ a b : Std.I64, 0 ≤ a.val → 0 ≤ b.val → b.val.toNat = n →
      gcd_i64_loop a b = ok (⟨Int.gcd a.val b.val⟩ : IScalar IScalarTy.I64) by
    exact H b.val.toNat a b ha hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro a b ha hb hn
    subst hn
    by_cases hbz : b = 0#i64
    · -- termination case
      rw [gcd_i64_step_eq a b hbz]
      have hbval : b.val = 0 := by rw [hbz]; simp
      have hgcd : Int.gcd a.val b.val = a.val.natAbs := by
        rw [hbval, Int.gcd_zero]
      rw [hgcd]
      congr 1
      -- a = ⟨a.val.natAbs⟩ since a.val ≥ 0
      apply IScalar.val_eq_imp
      have hpos : 2 * a.bv.toNat < 2^64 := by
        rw [← BitVec.toInt_pos_iff]; exact ha
      have hvaleq : a.val = (a.bv.toNat : ℤ) := by
        show a.bv.toInt = (a.bv.toNat : ℤ); exact BitVec.toInt_eq_toNat_of_lt hpos
      have hnatAbs : a.val.natAbs = a.bv.toNat := by
        rw [hvaleq]; simp
      have hbound : a.val.natAbs < 2^63 := by
        rw [hnatAbs]
        omega
      rw [i64_val_natCast a.val.natAbs hbound]
      exact (Int.natAbs_of_nonneg ha).symm
    · -- Euclidean step
      have hbz' : (b != 0#i64) = true := by simpa using hbz
      set m : Std.I64 := (⟨a.bv.srem b.bv⟩ : IScalar IScalarTy.I64) with hm_def
      have hm_eq : a % b = ok m := i64_mod_eq a b hbz'
      have hm_val : m.val = a.val % b.val := i64_mod_val a b ha
      have hbne : b.val ≠ 0 := by
        intro h; apply hbz; apply IScalar.val_eq_imp; simpa using h
      have hbpos : 0 < b.val := lt_of_le_of_ne hb (Ne.symm hbne)
      have hm_nonneg : 0 ≤ m.val := by rw [hm_val]; exact Int.emod_nonneg a.val hbne
      have hm_lt : m.val < b.val := by rw [hm_val]; exact Int.emod_lt_of_pos a.val hbpos
      rw [gcd_i64_step_ne a b m hbz' hm_eq]
      have hlt : m.val.toNat < b.val.toNat := by
        have : (m.val.toNat : ℤ) = m.val := Int.toNat_of_nonneg hm_nonneg
        have : (b.val.toNat : ℤ) = b.val := Int.toNat_of_nonneg hb
        omega
      have := IH m.val.toNat hlt b m hb hm_nonneg rfl
      rw [this]
      congr 1
      rw [hm_val]
      rw [Int.gcd_comm, Int.gcd_emod]

/-- Cumulative gcd fold over a list of integers, starting from `g`. -/
def gcdFold : Int → List Int → Int
  | g, [] => g
  | g, x :: xs => gcdFold (Int.gcd g x) xs

/-- `gcdFold g l` divides every element of `l` and also divides `g`. -/
theorem gcdFold_dvd (g : Int) (l : List Int) :
    (gcdFold g l ∣ g) ∧ (∀ x ∈ l, gcdFold g l ∣ x) := by
  induction l generalizing g with
  | nil => exact ⟨dvd_refl _, by simp⟩
  | cons x xs ih =>
    have ih' := ih (Int.gcd g x)
    refine ⟨?_, ?_⟩
    · exact ih'.1.trans (Int.gcd_dvd_left g x)
    · intro z hz
      rcases List.mem_cons.mp hz with heq | hz
      · subst heq
        show gcdFold (Int.gcd g z) xs ∣ z
        exact (ih'.1).trans (Int.gcd_dvd_right g z)
      · exact ih'.2 z (by simp [hz])

/-- The gcd fold is nonnegative when `g ≥ 0`. -/
theorem gcdFold_nonneg (g : Int) (l : List Int) (hg : 0 ≤ g) :
    0 ≤ gcdFold g l := by
  induction l generalizing g with
  | nil => simpa [gcdFold] using hg
  | cons x xs ih =>
    apply ih
    · show (0 : Int) ≤ Int.gcd g x
      exact Int.natCast_nonneg _

/-- A common divisor of `g` and all of `l` divides `gcdFold g l`. -/
theorem dvd_gcdFold (d g : Int) (l : List Int) (hg : d ∣ g) (hl : ∀ x ∈ l, d ∣ x) :
    d ∣ gcdFold g l := by
  induction l generalizing g with
  | nil => simpa [gcdFold] using hg
  | cons x xs ih =>
    apply ih
    · exact dvd_gcd hg (hl x (by simp))
    · intro y hy; exact hl y (by simp [hy])

/-- The gcd fold of a list with a positive seed and positive elements is positive. -/
theorem gcdFold_pos (g : Int) (l : List Int) (hg : 1 ≤ g) (hl : ∀ x ∈ l, 1 ≤ x) :
    1 ≤ gcdFold g l := by
  induction l generalizing g with
  | nil => simpa [gcdFold] using hg
  | cons x xs ih =>
    apply ih
    · show (1 : Int) ≤ (Int.gcd g x : Int)
      have : 0 < Int.gcd g x := Int.gcd_pos_of_ne_zero_left x (by omega)
      exact_mod_cast this
    · intro y hy; exact hl y (by simp [hy])

/-- Folding from `1` always yields `1`. -/
theorem gcdFold_one (l : List Int) : gcdFold 1 l = 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [gcdFold, Int.gcd_one_left]; exact ih

/-- Unfolding of `IsGCDAll 1 (g :: l)` as a raw proposition. -/
def IsGCDAllRaw (g : Int) (l : List Int) : Prop :=
  0 < g ∧ (∀ x ∈ l, g ∣ x) ∧ ∀ d : Int, 0 < d → (∀ y ∈ l, d ∣ y) → d ∣ g

/-- `IsGCDAllRaw 1 (g :: l)` holds iff the gcd fold of `g` and `l` equals `1`,
    when `g ≥ 1` and all elements of `l` are at least `1`. -/
theorem isGCDAll_one_iff_gcdFold (g : Int) (l : List Int)
    (hg : 1 ≤ g) (hl : ∀ x ∈ l, 1 ≤ x) :
    IsGCDAllRaw 1 (g :: l) ↔ gcdFold g l = 1 := by
  constructor
  · intro h
    have hpos : 1 ≤ gcdFold g l := gcdFold_pos g l hg hl
    have hdvd_g : gcdFold g l ∣ g := gcdFold_dvd g l |>.1
    have hdvd_l : ∀ x ∈ l, gcdFold g l ∣ x := gcdFold_dvd g l |>.2
    have hdvd_all : ∀ y ∈ (g :: l), gcdFold g l ∣ y := by
      intro y hy
      rcases List.mem_cons.mp hy with heq | hy
      · rw [heq]; exact hdvd_g
      · exact hdvd_l y (by simp [hy])
    have := h.2.2 (gcdFold g l) hpos hdvd_all
    have := Int.le_of_dvd (by norm_num) this
    omega
  · intro h
    refine ⟨by norm_num, ?_, ?_⟩
    · intro y _; exact one_dvd y
    · intro d hd hd_all
      have hd_g : d ∣ g := hd_all g (by simp)
      have hd_l : ∀ x ∈ l, d ∣ x := by
        intro x hx; exact hd_all x (by simp [hx])
      have := dvd_gcdFold d g l hd_g hd_l
      rw [h] at this
      exact this

/-- The body of `is_good_array_loop` computes one gcd fold step. -/
theorem is_good_array_loop_body (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize) :
    is_good_array_loop.body nums g i =
      (do
        if i < (Slice.len nums : ℕ) then
          let i2 ← Slice.index_usize nums i
          let g1 ← gcd_i64 g i2
          if g1 = 1#i64 then ok (done true)
          else let i3 ← i + 1#usize
               ok (cont (g1, i3))
        else ok (done (g = 1#i64)) :
        Result (ControlFlow (Std.I64 × Std.Usize) Bool)) := by
  show is_good_array_loop.body nums g i = _
  unfold is_good_array_loop.body
  rfl

/-- Reading a slice in bounds recovers the element. -/
theorem slice_index_usize_eq (nums : Slice Std.I64) (i : Std.Usize)
    (h : (i : ℕ) < nums.val.length) :
    Slice.index_usize nums i = ok (nums[i]!) := by
  unfold Slice.index_usize
  have hb : (nums[i]? : Option Std.I64) = some (nums[i]!) := by
    rw [Slice.getElem?_Usize_eq, Slice.getElem!_Usize_eq, List.getElem!_eq_getElem?_getD]
    cases hopt : ((nums.val : List Std.I64)[(i:ℕ)]?) with
    | none =>
      rw [List.getElem?_eq_none_iff] at hopt
      exact absurd hopt (by simp; omega)
    | some x => simp
  rw [hb]

/-- The loop computes the gcd fold over the remaining elements. -/
theorem is_good_array_loop_spec (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize)
    (hg : 1 ≤ g.val)
    (hrange_all : ∀ j : ℕ, j < nums.val.length → 1 ≤ (nums.val[j]!).val)
    (hi : (i : ℕ) ≤ (Slice.len nums : ℕ))
    (hlen_max : (Slice.len nums : ℕ) ≤ 100000) :
    is_good_array_loop nums g i =
      ok (decide (gcdFold g.val ((nums.val.map (fun x => x.val)).drop (i : ℕ)) = 1)) := by
  suffices H : ∀ n : ℕ, ∀ (nums : Slice Std.I64) (g : Std.I64) (i : Std.Usize),
      1 ≤ g.val → (∀ j : ℕ, j < nums.val.length → 1 ≤ (nums.val[j]!).val) →
      (i : ℕ) ≤ (Slice.len nums : ℕ) → (Slice.len nums : ℕ) - (i : ℕ) = n →
      (Slice.len nums : ℕ) ≤ 100000 →
      is_good_array_loop nums g i =
        ok (decide (gcdFold g.val ((nums.val.map (fun x => x.val)).drop (i : ℕ)) = 1)) by
    exact H ((Slice.len nums : ℕ) - (i : ℕ)) nums g i hg hrange_all hi rfl hlen_max
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro nums g i hg hrange_all hi hn hlen_max
    rw [show is_good_array_loop nums g i =
        loop (fun (g1, i1) => is_good_array_loop.body nums g1 i1) (g, i) from rfl,
        loop_step]
    simp only []
    rw [is_good_array_loop_body]
    by_cases hcase : (i : ℕ) < (Slice.len nums : ℕ)
    · -- in range: process one element
      rw [if_pos hcase]
      have hidx : Slice.index_usize nums i = ok (nums[i]!) := by
        have := slice_index_usize_eq nums i hcase
        simpa using this
      have hi2val : 0 ≤ (nums[i]!).val := by
        have h := hrange_all (i : ℕ) hcase
        rw [show nums.val[(i:ℕ)]! = nums[i]! from by
          simp only [List.getElem!_eq_getElem?_getD, Slice.getElem!_Usize_eq]] at h
        omega
      set s : Std.I64 := (⟨Int.gcd g.val (nums[i]!).val⟩ : IScalar IScalarTy.I64) with hs_def
      have hgcd : gcd_i64 g (nums[i]!) = ok s :=
        gcd_i64_spec g (nums[i]!) (by omega) hi2val
      rw [hidx]
      -- Reduce the binds over `ok` values.
      simp only [bind_ok]
      rw [hgcd]
      simp only [bind_ok]
      by_cases hs1 : s = 1#i64
      · rw [if_pos hs1]
        have hdrop : (nums.val.map (fun x => x.val)).drop (i : ℕ)
            = (nums[i]!).val :: (nums.val.map (fun x => x.val)).drop ((i : ℕ) + 1) := by
          have hlen : (i : ℕ) < (nums.val.map (fun x => x.val)).length := by
            simpa [Slice.len] using hcase
          rw [List.drop_eq_getElem_cons hlen]
          congr 1
          simp only [List.getElem_map, List.getElem!_eq_getElem?_getD,
            Slice.getElem!_Usize_eq, List.getElem?_eq_getElem (by simpa [Slice.len] using hcase),
            Option.getD_some]
        have hglt : (Int.gcd g.val (nums[i]!).val : ℕ) < 2^63 := by
          have h1 := i64_natAbs_lt_of_nonneg g (by omega)
          have h2 := i64_natAbs_lt_of_nonneg (nums[i]!) hi2val
          have hdvd : (Int.gcd g.val (nums[i]!).val : ℕ) ∣ g.val.natAbs :=
            Nat.gcd_dvd_left _ _
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hval : s.val = (Int.gcd g.val (nums[i]!).val : Int) := by
          rw [hs_def]
          exact i64_val_natCast (Int.gcd g.val (nums[i]!).val) hglt
        have hsv : s.val = 1 := by rw [hs1]; simp
        rw [hval] at hsv
        have hg1 : (Int.gcd g.val (nums[i]!).val : Int) = 1 := hsv
        have hgfone : gcdFold g.val ((nums.val.map (fun x => x.val)).drop (i : ℕ)) = 1 := by
          rw [hdrop, gcdFold, hg1]
          exact gcdFold_one _
        rw [hgfone]
        simp only [bind_ok, decide_true]
      · rw [if_neg hs1]
        -- continue the loop with the successor index
        have hi1 : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by
          have h32 : 32 ≤ UScalarTy.Usize.numBits := by
            have := System.Platform.numBits_eq
            rcases this with h | h <;> rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl] <;> omega
          have hilt : (i : ℕ) < (Slice.len nums : ℕ) := hcase
          have hle : (Slice.len nums : ℕ) ≤ 100000 := hlen_max
          calc (i : ℕ) + 1 ≤ 100000 := by omega
            _ < 2 ^ 32 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
        have hadd := uscalar_add_one_eq i hi1
        -- reduce the inner bind over the `ok` value
        rw [show (do let i3 ← i + 1#usize; ok (cont (s, i3)) :
            Result (ControlFlow (Std.I64 × Std.Usize) Bool))
            = ok (cont (s, (⟨⟨(i : ℕ) + 1, hi1⟩⟩ : Std.Usize))) from by
              rw [hadd]; exact bind_ok _ _]
        simp only [bind_ok]
        -- now the goal is `is_good_array_loop nums s v = ...`
        set v : Std.Usize := (⟨⟨(i : ℕ) + 1, hi1⟩⟩ : Std.Usize) with hv_def
        have hvval : (v : ℕ) = (i : ℕ) + 1 := rfl
        have hglt0 : (Int.gcd g.val (nums[i]!).val : ℕ) < 2^63 := by
          have h1 := i64_natAbs_lt_of_nonneg g (by omega)
          have h2 := i64_natAbs_lt_of_nonneg (nums[i]!) hi2val
          have hdvd : (Int.gcd g.val (nums[i]!).val : ℕ) ∣ g.val.natAbs :=
            Nat.gcd_dvd_left _ _
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hval0 : s.val = (Int.gcd g.val (nums[i]!).val : Int) := by
          rw [hs_def]
          exact i64_val_natCast (Int.gcd g.val (nums[i]!).val) hglt0
        have hg_pos : 1 ≤ s.val := by
          rw [hval0]
          have : 0 < Int.gcd g.val (nums[i]!).val :=
            Int.gcd_pos_of_ne_zero_left _ (by omega)
          exact_mod_cast this
        have hv_le : (v : ℕ) ≤ (Slice.len nums : ℕ) := by
          rw [hvval]; omega
        have hn' : (Slice.len nums : ℕ) - (v : ℕ) = n - 1 := by
          rw [hvval]; omega
        have hn1 : n - 1 < n := by omega
        have hIH := IH (n - 1) hn1 nums s v hg_pos hrange_all hv_le hn' hlen_max
        -- drop decomposition (same as in the pos-sub-pos branch)
        have hdrop : (nums.val.map (fun x => x.val)).drop (i : ℕ)
            = (nums[i]!).val :: (nums.val.map (fun x => x.val)).drop ((i : ℕ) + 1) := by
          have hlen : (i : ℕ) < (nums.val.map (fun x => x.val)).length := by
            simpa [Slice.len] using hcase
          rw [List.drop_eq_getElem_cons hlen]
          congr 1
          simp only [List.getElem_map, List.getElem!_eq_getElem?_getD,
            Slice.getElem!_Usize_eq, List.getElem?_eq_getElem (by simpa [Slice.len] using hcase),
            Option.getD_some]
        -- the two gcdFolds are equal
        have hgfe : gcdFold s.val ((nums.val.map (fun x => x.val)).drop (v : ℕ))
            = gcdFold g.val ((nums.val.map (fun x => x.val)).drop (i : ℕ)) := by
          have hvdrop : (nums.val.map (fun x => x.val)).drop (v : ℕ)
              = (nums.val.map (fun x => x.val)).drop ((i : ℕ) + 1) := by
            rw [hvval]
          rw [hvdrop, hdrop]
          show gcdFold s.val _ = gcdFold (Int.gcd g.val (nums[i]!).val) _
          rw [hval0]
        -- unfold the loop one step and close
        show is_good_array_loop nums s v = _
        rw [hIH, hgfe]
    · -- out of range: terminate
      rw [if_neg (by omega)]
      simp only [bind_ok]
      have hilen : (i : ℕ) = (Slice.len nums : ℕ) := by omega
      have hdrop : (nums.val.map (fun x => x.val)).drop (i : ℕ) = [] := by
        apply List.drop_eq_nil_of_le
        rw [hilen]
        simp [Slice.len]
      rw [hdrop]
      show ok (decide (g = 1#i64)) = ok (decide (gcdFold g.val [] = 1))
      rw [gcdFold]
      congr 1
      have hval1 : ((1#i64 : Std.I64)).val = 1 := by simp
      rw [decide_eq_decide]
      constructor
      · intro h
        have := congrArg IScalar.val h
        rw [hval1] at this
        exact this
      · intro h
        apply IScalar.val_eq_imp
        show g.val = (1#i64).val
        rw [h, hval1]

end AegisDev.IsGoodArray

end -- Aegis.IsGoodArray.SpecHelpers

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray
  open AegisDev.IsGoodArray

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
    -- length facts
    have hlen_eq : (contents nums).length = (Slice.len nums : ℕ) := by
      show (nums.val.map (fun x => x.val)).length = (Slice.len nums : ℕ)
      rw [List.length_map]; rfl
    have h0 : 0 < (Slice.len nums : ℕ) := by
      rw [← hlen_eq]; omega
    -- range hypothesis on slice elements
    have hrange_all : ∀ j : ℕ, j < nums.val.length → 1 ≤ (nums.val[j]!).val := by
      intro j hj
      have hx : (nums.val[j]!).val ∈ contents nums := by
        have heq : nums.val[j]! = nums.val[j] := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        simp only [contents, List.mem_map]
        exact ⟨nums.val[j], List.getElem_mem hj, by rw [← heq]⟩
      have := hrange _ hx
      omega
    -- the first element is ≥ 1
    have h0lt : (0 : ℕ) < nums.val.length := by simpa using h0
    have hfirst : (nums.val[0]!).val ∈ contents nums := by
      have heq : nums.val[0]! = nums.val[0] := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0lt, Option.getD_some]
      simp only [contents, List.mem_map]
      exact ⟨nums.val[0], List.getElem_mem h0lt, by rw [← heq]⟩
    have hg1 : 1 ≤ (nums[0]!).val := by
      have h := hrange _ hfirst
      have heq : nums.val[(0:ℕ)]! = nums[0]! := by simp
      rw [heq] at h
      exact h.1
    -- unfold the main function
    have hne : ((Slice.len nums : Std.Usize)) ≠ 0#usize := by
      intro h
      have h2 : (Slice.len nums : Std.Usize).val = (0#usize : Std.Usize).val :=
        congrArg UScalar.val h
      have h3 : (Slice.len nums : Std.Usize).val = (Slice.len nums : ℕ) := rfl
      have h4 : (0#usize : Std.Usize).val = 0 := rfl
      rw [h3, h4] at h2
      omega
    have hidx0 : Slice.index_usize nums (0#usize) = ok (nums[0]!) := by
      apply slice_index_usize_eq
      simpa using h0
    refine ⟨decide (gcdFold (nums[0]!).val ((contents nums).drop 1) = 1), ?_, ?_⟩
    · -- compute the result via the loop specification
      show is_good_array nums = ok (decide (gcdFold (nums[0]!).val ((contents nums).drop 1) = 1))
      have heq : is_good_array nums
          = is_good_array_loop nums (nums[0]!) 1#usize := by
        unfold is_good_array
        rw [if_neg hne, hidx0]
        exact bind_ok _ _
      rw [heq]
      have hloop := is_good_array_loop_spec nums (nums[0]!) 1#usize hg1 hrange_all
        (show ((1#usize : Std.Usize) : ℕ) ≤ (Slice.len nums : ℕ) by
          have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
          rw [h1]; exact h0)
        (by rw [← hlen_eq]; exact hlen_max)
      rw [hloop]
      congr 2
    · -- the boolean condition is equivalent to IsGCDAll
      rw [decide_eq_true_eq]
      -- contents nums = nums[0]! :: drop 1
      have hcons : contents nums = (nums[0]!).val :: (contents nums).drop 1 := by
        have hlen : (0 : ℕ) < (contents nums).length := by rw [hlen_eq]; exact h0
        have hget : (contents nums)[0] = (nums[0]!).val := by
          have hs : nums[0]! = nums.val[0]! := by simp
          rw [hs]
          simp only [contents, List.getElem_map]
          congr 1
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h0lt,
            Option.getD_some]
        have hkey : (contents nums)[0] :: (contents nums).drop 1 = contents nums := by
          rw [List.getElem_cons_drop (i := 0) hlen, List.drop_zero]
        rw [hget] at hkey
        exact hkey.symm
      have hl : ∀ x ∈ (contents nums).drop 1, 1 ≤ x := by
        intro x hx
        have hxmem : x ∈ contents nums := List.mem_of_mem_drop hx
        exact (hrange _ hxmem).1
      rw [hcons]
      show (gcdFold (nums[0]!).val ((contents nums).drop 1) = 1) ↔
        IsGCDAllRaw 1 ((nums[0]!).val :: (contents nums).drop 1)
      exact (isGCDAll_one_iff_gcdFold (nums[0]!).val ((contents nums).drop 1) hg1 hl).symm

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
    sorry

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
