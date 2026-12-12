import Aegis.IsGoodArray.Code.Funs

/-
Proof of `spec_4` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.Code.DevGcd

/-!
Characterization of the scalar `gcd_i64` and supporting lemmas for the
`is_good_array` "bad common divisor" property.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.IsGoodArray

namespace DevGcd

theorem body_zero (a b : Std.I64) (hb : b.val = 0) :
    Aegis.IsGoodArray.gcd_i64_loop.body a b = ok (done a) := by
  unfold Aegis.IsGoodArray.gcd_i64_loop.body
  have hb0 : b = 0#i64 := by
    have hbv : b.bv = 0 := BitVec.eq_of_toInt_eq hb
    have hz : (0#i64 : Std.I64).bv = 0 := by
      exact BitVec.eq_of_toInt_eq (by decide)
    have : b.bv = (0#i64 : Std.I64).bv := by rw [hbv, hz]
    exact congrArg IScalar.mk this
  simp [hb0]

/-- The scalar `%` on `I64`, when the divisor is nonzero, gives a remainder whose
integer value is `a.val.tmod b.val`. -/
theorem mod_eq (a b : Std.I64) (hb : b.val ≠ 0) :
    ∃ r : Std.I64, a % b = ok r ∧ r.val = a.val.tmod b.val := by
  refine ⟨a.bv.srem b.bv#iscalar, ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem a b = _
    unfold Aeneas.Std.IScalar.rem
    have hb0 : ((↑b : ℤ) != 0) = true := by
      simp only [ne_eq] at hb
      exact of_decide_eq_true (by simpa using hb)
    rw [if_pos hb0]
  · have hval : ∀ x : Std.I64, x.val = x.bv.toInt := fun x => by exact?
    rw [hval, BitVec.toInt_srem]
    rfl

/-- When the divisor is nonzero, one step of `gcd_i64` recurses on `(b, a % b)`. -/
theorem gcd_step (a b : Std.I64) (hb : b.val ≠ 0) :
    ∃ r : Std.I64, a % b = ok r ∧
      Aegis.IsGoodArray.gcd_i64 a b = Aegis.IsGoodArray.gcd_i64 b r := by
  obtain ⟨r, hr, -⟩ := mod_eq a b hb
  refine ⟨r, hr, ?_⟩
  have hbody : Aegis.IsGoodArray.gcd_i64_loop.body a b = ok (cont (b, r)) := by
    unfold Aegis.IsGoodArray.gcd_i64_loop.body
    have hb0 : b ≠ 0#i64 := by
      intro h; apply hb; rw [h]; decide
    rw [if_pos (by simp [hb0])]
    rw [hr]
    simp only [bind_ok]
  unfold Aegis.IsGoodArray.gcd_i64 Aegis.IsGoodArray.gcd_i64_loop Aeneas.Std.loop
  dsimp only
  rw [hbody]
  simp only [bind_ok]
  conv_lhs => unfold Aeneas.Std.loop

/-- When the divisor is zero, `gcd_i64` returns the dividend. -/
theorem gcd_zero (a : Std.I64) :
    Aegis.IsGoodArray.gcd_i64 a (0#i64) = ok a := by
  unfold Aegis.IsGoodArray.gcd_i64 Aegis.IsGoodArray.gcd_i64_loop Aeneas.Std.loop
  have hbody : Aegis.IsGoodArray.gcd_i64_loop.body a (0#i64) = ok (done a) :=
    body_zero a (0#i64) rfl
  dsimp only
  rw [hbody]
  simp only [bind_ok]

/-- The result of `gcd_i64` is divisible by any common divisor of the inputs and is
positive, provided the inputs are positive. -/
theorem gcd_div (a b : Std.I64) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val)
    (d : Int) (hda : d ∣ a.val) (hdb : d ∣ b.val) :
    ∃ c : Std.I64, Aegis.IsGoodArray.gcd_i64 a b = ok c ∧ d ∣ c.val ∧ 1 ≤ c.val := by
  generalize hn : b.val.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n IH =>
    subst hn
    obtain ⟨r', hr', hstep_eq⟩ := gcd_step a b (by omega)
    have hr'_val : r'.val = a.val.tmod b.val := by
      obtain ⟨r, hr, hrval⟩ := mod_eq a b (by omega)
      have heq : r' = r := by
        have hbo : ok r' = ok r := by rw [← hr', ← hr]
        simpa only [Result.ok.injEq] using hbo
      rw [heq, hrval]
    have hnonneg : 0 ≤ r'.val := by
      rw [hr'_val]; exact Int.tmod_nonneg _ (by omega)
    have hlt : r'.val < b.val := by
      rw [hr'_val]; exact Int.tmod_lt_of_pos _ (by omega)
    by_cases hzero : r'.val = 0
    · have hr'0 : r' = 0#i64 := by
        have hbv : r'.bv = (0#i64 : Std.I64).bv := by
          apply BitVec.eq_of_toInt_eq
          have hz : (0#i64 : Std.I64).bv.toInt = 0 := by decide
          show r'.bv.toInt = (0#i64 : Std.I64).bv.toInt
          rw [hz]; exact hzero
        exact congrArg IScalar.mk hbv
      refine ⟨b, ?_, hdb, hb⟩
      rw [hstep_eq, hr'0, gcd_zero]
    · have hr'1 : 1 ≤ r'.val := by omega
      have hdmod : d ∣ r'.val := by
        have hd_a : d ∣ a.val := hda
        have hd_bmul : d ∣ b.val * a.val.tdiv b.val := Dvd.dvd.mul_right hdb _
        have heq : r'.val = a.val.tmod b.val := hr'_val
        have hd_mod : d ∣ a.val.tmod b.val := by
          have : a.val.tmod b.val = a.val - b.val * a.val.tdiv b.val := by
            have := Int.mul_tdiv_add_tmod a.val b.val
            omega
          rw [this]; exact dvd_sub hd_a hd_bmul
        rw [heq]; exact hd_mod
      have hmeasure : r'.val.natAbs < b.val.natAbs := by
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnonneg hlt
      obtain ⟨c, hgc, hdc, hc1⟩ := IH r'.val.natAbs hmeasure b r' hb hr'1 hdb hdmod rfl
      refine ⟨c, ?_, hdc, hc1⟩
      rw [hstep_eq]; exact hgc

/-- Adding `1` to a `Usize` whose value is below `cMax` gives the obvious result, with no
overflow. -/
theorem uscalar_add_one (i : Std.Usize)
    (h : i.val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize) :
    (i + 1#usize : Result Std.Usize)
      = ok (Std.UScalar.ofNat (i.val + 1) h) := by
  have hlt : i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits := by
    have h1 : Std.UScalar.cMax Std.UScalarTy.Usize ≤ Std.UScalar.rMax Std.UScalarTy.Usize :=
      Std.UScalar.cMax_le_rMax _
    have h2 : Std.UScalar.rMax Std.UScalarTy.Usize = 2 ^ (Std.UScalarTy.Usize).numBits - 1 :=
      Std.UScalar.rMax_eq_pow_numBits _
    omega
  show Aeneas.Std.UScalar.add i (Std.Usize.ofNat (1:Nat) _) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.ofNat
  have hcb : ∀ v : ℕ, v ≤ Std.UScalar.cMax Std.UScalarTy.Usize →
      Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize v = true := by
    intro v hv
    simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
    have h1 : Std.UScalar.cMax Std.UScalarTy.Usize ≤ Std.UScalar.rMax Std.UScalarTy.Usize :=
      Std.UScalar.cMax_le_rMax _
    have h2 : Std.UScalar.rMax Std.UScalarTy.Usize = 2 ^ (Std.UScalarTy.Usize).numBits - 1 :=
      Std.UScalar.rMax_eq_pow_numBits _
    omega
  split_ifs with hcond
  · rfl
  · exfalso
    apply hcond
    simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
    show i.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits
    have h1 : Std.UScalar.cMax Std.UScalarTy.Usize ≤ Std.UScalar.rMax Std.UScalarTy.Usize :=
      Std.UScalar.cMax_le_rMax _
    have h2 : Std.UScalar.rMax Std.UScalarTy.Usize = 2 ^ (Std.UScalarTy.Usize).numBits - 1 :=
      Std.UScalar.rMax_eq_pow_numBits _
    omega

/-- Indexing a slice in bounds via `index_usize` returns the element. -/
theorem index_usize_ok (nums : Slice Std.I64) (j : Std.Usize) (hj : j < (Slice.len nums)) :
    Slice.index_usize nums j = ok (nums.val[j.val]) := by
  unfold Slice.index_usize
  have hlt : j.val < nums.val.length := by simpa using hj
  have hb : nums[j]? = some (nums.val[j.val]) := List.getElem?_eq_getElem hlt
  rw [hb]
  rfl

/-- The gcd loop, started from a `g` divisible by `d` and positive, never reaches a state
where the running gcd becomes `1`; hence it returns `false`. -/
theorem loop_false (nums : Slice Std.I64) (d : Int) (hd : 1 < d)
    (hlenb : (Slice.len nums).val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize)
    (helt : ∀ j : Std.Usize, j < (Slice.len nums) →
      ∃ v : Std.I64, Slice.index_usize nums j = ok v ∧ 1 ≤ v.val ∧ d ∣ v.val) :
    ∀ (m : Nat) (g : Std.I64) (i : Std.Usize),
      (Slice.len nums).val - i.val = m → d ∣ g.val → 1 ≤ g.val →
      is_good_array_loop nums g i = ok false := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro g i hm hdg hg1
    unfold Aegis.IsGoodArray.is_good_array_loop Aeneas.Std.loop
    by_cases hlt : i < (Slice.len nums)
    · have hbody : is_good_array_loop.body nums g i =
          (if i < (Slice.len nums) then do
              let i2 ← Slice.index_usize nums i
              let g1 ← gcd_i64 g i2
              if g1 = 1#i64 then ok (done true)
                else do
                  let i3 ← i + 1#usize
                  ok (cont (g1, i3))
            else ok (done (decide (g = 1#i64)))) := by
        unfold Aegis.IsGoodArray.is_good_array_loop.body
        rfl
      dsimp only
      rw [hbody, if_pos hlt]
      obtain ⟨i2, hi2eq, hi2pos, hi2dvd⟩ := helt i hlt
      rw [hi2eq]
      simp only [bind_ok]
      obtain ⟨g1, hg1eq, hg1dvd, hg1pos⟩ := gcd_div g i2 hg1 hi2pos d hdg hi2dvd
      rw [hg1eq]
      simp only [bind_ok]
      have hgne1 : g1 ≠ 1#i64 := by
        intro h
        have hv : g1.val = 1 := by rw [h]; decide
        have : d ∣ (1 : Int) := by rw [← hv]; exact hg1dvd
        have := Int.le_of_dvd (by norm_num) this
        omega
      rw [if_neg hgne1]
      have hib : i.val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by
        have : i.val < (Slice.len nums).val := lt_of_lt_of_le (by exact hlt) (le_refl _)
        omega
      rw [show (i + 1#usize : Result Std.Usize)
            = ok (Std.UScalar.ofNat (i.val + 1) hib) from uscalar_add_one i hib]
      simp only [bind_ok]
      have hilt : i.val < (Slice.len nums).val := by exact hlt
      refine IH ((Slice.len nums).val
          - (Std.UScalar.ofNat (i.val + 1) hib).val) ?_ g1
        (Std.UScalar.ofNat (i.val + 1) hib) rfl hg1dvd hg1pos
      have hval : (Std.UScalar.ofNat (i.val + 1) hib).val = i.val + 1 := rfl
      rw [hval, ← hm]
      omega
    · have hbody : is_good_array_loop.body nums g i = ok (done (decide (g = 1#i64))) := by
        unfold Aegis.IsGoodArray.is_good_array_loop.body
        rw [if_neg hlt]
      dsimp only
      rw [hbody]
      simp only [bind_ok]
      have hgne : g ≠ 1#i64 := by
        intro h
        have hv : g.val = 1 := by rw [h]; decide
        have : d ∣ (1 : Int) := by rw [← hv]; exact hdg
        have := Int.le_of_dvd (by norm_num) this
        omega
      simp only [hgne, decide_false]

end DevGcd

end -- Aegis.IsGoodArray.Code.DevGcd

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
    obtain ⟨d, hd1, hdvdall⟩ := hd
    -- length facts
    have hlen_eq : (Slice.len nums).val = (contents nums).length := by
      simp only [contents, List.length_map]
      rfl
    have hlen_pos : 0 < (Slice.len nums).val := by
      rw [hlen_eq]; omega
    have hlen_lt : (Slice.len nums) ≠ 0#usize := by
      intro h0
      have : (Slice.len nums).val = 0 := by rw [h0]; rfl
      omega
    -- membership helper: the element at any in-range index is in the contents list
    have hmem : ∀ j : Std.Usize, (hj : j < (Slice.len nums)) →
        ((nums.val[j.val]'(by simpa using hj)).val : Int) ∈ contents nums := by
      intro j hj
      simp only [contents, List.mem_map]
      exact ⟨nums.val[j.val], List.getElem_mem _, rfl⟩
    -- the element at index 0 is in the contents list
    have h0lt : (0 : Nat) < (Slice.len nums).val := hlen_pos
    have hmem0 : ((nums.val[0]'h0lt).val : Int) ∈ contents nums := by
      simp only [contents, List.mem_map]
      exact ⟨nums.val[0], List.getElem_mem _, rfl⟩
    -- build the hypothesis required by loop_false
    have helt : ∀ j : Std.Usize, j < (Slice.len nums) →
        ∃ v : Std.I64, Slice.index_usize nums j = ok v ∧ 1 ≤ v.val ∧ d ∣ v.val := by
      intro j hj
      refine ⟨nums.val[j.val]'(by simpa using hj), DevGcd.index_usize_ok nums j hj, ?_, ?_⟩
      · exact (hrange _ (hmem j hj)).1
      · exact hdvdall _ (hmem j hj)
    -- the length bound needed to avoid UScalar overflow in the loop
    have hlenb : (Slice.len nums).val + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by
      have h1 : Std.UScalar.cMax Std.UScalarTy.Usize
          = Std.UScalar.rMax Std.UScalarTy.U32 := rfl
      have h2 : Std.UScalar.rMax Std.UScalarTy.U32
          = 2 ^ (Std.UScalarTy.U32).numBits - 1 :=
        Std.UScalar.rMax_eq_pow_numBits _
      have h3 : (Std.UScalarTy.U32).numBits = 32 := rfl
      rw [h1, h2, h3]
      have : (contents nums).length ≤ 100000 := hlen_max
      rw [hlen_eq] at *
      omega
    -- unfold `is_good_array`
    have hidx0 : Slice.index_usize nums (0#usize)
        = ok (nums.val[0]'h0lt) := by
      have := DevGcd.index_usize_ok nums (0#usize) (by simpa using hlen_pos)
      exact this
    have hgood : is_good_array nums = ok false := by
      unfold is_good_array
      rw [if_neg hlen_lt, hidx0]
      -- after the bind, the loop starts from g = nums[0], i = 1
      simp only [bind_ok]
      -- apply the loop lemma
      refine DevGcd.loop_false nums d hd1 hlenb helt
        ((Slice.len nums).val - (1#usize).val)
        (nums.val[0]'h0lt) (1#usize) ?_ ?_ ?_
      · rfl
      · -- d ∣ nums[0].val
        exact hdvdall _ hmem0
      · -- 1 ≤ nums[0].val
        exact (hrange _ hmem0).1
    exact ⟨false, hgood, rfl⟩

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
