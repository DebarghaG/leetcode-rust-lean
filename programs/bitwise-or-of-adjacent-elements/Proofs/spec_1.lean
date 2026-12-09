import Aegis.OrArray.Code.Funs

/-
Proof of `spec_1` (bitwise-or-of-adjacent-elements).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Proofs.OrArrayHelpers

/-!
Helper lemmas for reasoning about `or_array`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.OrArray

namespace Aegis.OrArray.Proofs

/-- One-step unfolding of `or_array_loop`. -/
theorem or_array_loop_step (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64) (i : Usize) :
    or_array_loop nums n out i =
      (do let r ← or_array_loop.body nums n out i
          match r with
            | cont x => or_array_loop nums n x.1 x.2
            | done x => ok x) := by
  conv_lhs => rw [or_array_loop.eq_def]
  unfold Aeneas.Std.loop
  simp only [or_array_loop.eq_def, Prod.mk.eta]
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

#print or_array_loop.body

/-- The list of adjacent OR pairs starting from index `i` up to index `n-2`,
    where `n = L.length`. -/
def pairsFrom (L : List I64) (i : Nat) : List I64 :=
  ((L.drop i).zip (L.drop i).tail).map (fun p => p.1 ||| p.2)

theorem pairsFrom_zero_eq (L : List I64) :
    pairsFrom L 0 = (L.zip L.tail).map (fun p => p.1 ||| p.2) := by
  unfold pairsFrom
  simp

theorem pairsFrom_length (L : List I64) (h : 1 ≤ L.length) :
    (pairsFrom L 0).length = L.length - 1 := by
  rw [pairsFrom_zero_eq, List.length_map, List.length_zip, List.length_tail]
  omega

theorem pairsFrom_getElem (L : List I64) (i : Nat) (h : i + 1 < L.length)
    (hi : i < (pairsFrom L 0).length) :
    (pairsFrom L 0)[i]'hi = L[i]'(by omega) ||| L[i + 1]'(by omega) := by
  have hval : (pairsFrom L 0)[i]'hi =
      ((L.zip L.tail).map (fun p => p.1 ||| p.2))[i]'(by
        rw [List.length_map, List.length_zip, List.length_tail]; omega) := by
    congr 1
  rw [hval, List.getElem_map, List.getElem_zip]
  simp only [List.getElem_tail]

theorem pairsFrom_cons (L : List I64) (i : Nat) (hi : i + 1 < L.length) :
    pairsFrom L i = (L[i] ||| L[i + 1]) :: pairsFrom L (i + 1) := by
  unfold pairsFrom
  have h1 : L.drop i = L[i] :: L.drop (i + 1) := (List.getElem_cons_drop (by omega)).symm
  have h3 : L.drop (i + 1) = L[i + 1] :: L.drop (i + 2) :=
    (List.getElem_cons_drop (by omega)).symm
  rw [h1]
  simp only [List.tail_cons]
  rw [show L.drop (i + 1) = L[i + 1] :: L.drop (i + 2) from h3]
  rw [List.zip_cons_cons, List.map_cons]
  congr 1

theorem pairsFrom_nil (L : List I64) (i : Nat) (hi : L.length ≤ i + 1) :
    pairsFrom L i = [] := by
  unfold pairsFrom
  have htail : (L.drop i).tail = [] := by
    rw [List.tail_eq_nil_iff]
    have hlen : (L.drop i).length ≤ 1 := by rw [List.length_drop]; omega
    omega
  rw [htail]
  simp

theorem index_usize_eq (s : Slice I64) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'h) := by
  unfold Slice.index_usize
  rw [show s[i]? = some (s.val[i.val]'h) from by
    show s.val[i.val]? = _; exact List.getElem?_eq_getElem h]

theorem UScalar_add_eq (a b : Usize) (h : a.val + b.val < 2 ^ (UScalarTy.Usize.numBits)) :
    Aeneas.Std.UScalar.add a b = ok (⟨a.val + b.val, h⟩ : Usize) := by
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos (by simp [UScalar.check_bounds]; exact h)]
  rfl

theorem small_bound (i : Usize) (hi : i.val < 100) :
    i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := UScalarTy.Usize_numBits_eq
  rw [hb]
  have h100 : (100 : Nat) < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  omega

theorem push_ok (v : alloc.vec.Vec I64) (x : I64) (h : (v.val.length + 1) ≤ U32.max) :
    ∃ r : alloc.vec.Vec I64, (alloc.vec.Vec.push v x) = ok r ∧ r.val = v.val.concat x := by
  have hU32 : (U32.max : Nat) = 4294967295 := by
    rw [← UScalar.max_UScalarTy_U32_eq, UScalar.max_U32_eq]
  have hcond : (decide ((v.val.length + 1) ≤ U32.max) || decide ((v.val.length + 1) ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true]; left; rw [decide_eq_true_eq, hU32]; omega
  unfold alloc.vec.Vec.push
  rw [dif_pos hcond]
  refine ⟨alloc.vec.Vec.from (v.val.concat x) _, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val]

theorem body_step (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64) (i : Usize)
    (hnlen : n.val = nums.val.length)
    (hi : i.val < nums.val.length) (hlt : i.val + 1 < nums.val.length)
    (hi1 : i.val + 1 < nums.val.length)
    (hn : nums.val.length ≤ 100)
    (hout : out.val.length ≤ U32.max - 1) :
    ∃ (c : Usize) (out1 : alloc.vec.Vec I64), c.val = i.val + 1 ∧
      out1.val = out.val.concat (nums.val[i.val] ||| nums.val[i.val+1]) ∧
      or_array_loop.body nums n out i = ok (cont (out1, c)) := by
  have hilt100 : i.val < 100 := by omega
  have hbound : i.val + (1:Nat) < 2 ^ (UScalarTy.Usize.numBits) := small_bound i hilt100
  have hadd : Aeneas.Std.UScalar.add i (1#usize) = ok (⟨i.val + 1, hbound⟩ : Usize) :=
    UScalar_add_eq i (1#usize) (by simpa using hbound)
  have hU32 : (U32.max : Nat) = 4294967295 := by
    rw [← UScalar.max_UScalarTy_U32_eq, UScalar.max_U32_eq]
  have hpush := push_ok out (nums.val[i.val] ||| nums.val[i.val+1]) (by rw [hU32]; omega)
  obtain ⟨out1, hpush_eq, hpush_val⟩ := hpush
  unfold or_array_loop.body
  rw [show (i + 1#usize) = Aeneas.Std.UScalar.add i (1#usize) from rfl, hadd]
  rw [Std.pure_bind]
  have hcondlt : ((⟨i.val+1, hbound⟩ : Usize)) < n :=
    (UScalar.lt_equiv _ _).mpr (by rw [hnlen]; exact hlt)
  rw [if_pos hcondlt]
  rw [index_usize_eq nums i hi]
  rw [Std.pure_bind]
  rw [index_usize_eq nums (⟨i.val+1, hbound⟩ : Usize)
    (show i.val + 1 < nums.val.length from hi1)]
  simp only [Aeneas.Std.lift, Std.pure_bind]
  refine ⟨⟨i.val+1, hbound⟩, out1, rfl, hpush_val, ?_⟩
  exact hpush_eq ▸ Std.pure_bind out1
    (fun out1 => ok (cont (out1, (⟨i.val + 1, hbound⟩ : Usize))))

/-- Characterization of `or_array_loop`: starting from index `i`, the loop
    produces the accumulator `out` appended with all adjacent OR pairs from
    index `i` onward. -/
theorem or_array_loop_result (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64)
    (i : Usize) (hnlen : n.val = nums.val.length) (hn : i.val ≤ n.val) (hn100 : n.val ≤ 100)
    (hout : out.val.length + (n.val - i.val) ≤ U32.max) :
    ∃ r : alloc.vec.Vec I64, or_array_loop nums n out i = ok r ∧
      r.val = out.val ++ pairsFrom nums.val i.val := by
  -- strong induction on n - i
  revert hnlen hn hn100 hout
  generalize hm : n.val - i.val = m
  induction m using Nat.strong_induction_on generalizing i out with
  | _ m ih =>
    rw [or_array_loop_step]
    by_cases hlt : i.val + 1 < n.val
    · -- step case: i.val + 1 < n.val
      intro hnlen hn hn100 hout
      have hbnd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb : UScalarTy.Usize.numBits = System.Platform.numBits := UScalarTy.Usize_numBits_eq
        rw [hb]
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have hU32 : (U32.max : Nat) = 4294967295 := by
        rw [← UScalar.max_UScalarTy_U32_eq, UScalar.max_U32_eq]
      have hltlen : i.val + 1 < nums.val.length := by rw [← hnlen]; exact hlt
      have hi : i.val < nums.val.length := by rw [← hnlen]; omega
      -- the body produces a cont, recurse via ih
      obtain ⟨c, out1, hcval, hout1val, hbody⟩ :=
        body_step nums n out i hnlen hi hltlen hltlen (by rw [← hnlen]; exact hn100)
          (by rw [hU32]; omega)
      -- recurse: n - c.val = m - 1 < m
      have hmlt : n.val - c.val < m := by rw [hcval]; omega
      have hci : c.val ≤ n.val := by rw [hcval]; omega
      have hout' : out1.val.length + (n.val - c.val) ≤ U32.max := by
        rw [hout1val, List.length_concat]
        -- out1.length = out.length + 1; n - c = n - (i+1) = (n-i) - 1
        omega
      obtain ⟨r, hr_eq, hr_val⟩ := ih (n.val - c.val) hmlt out1 c rfl hnlen hci hn100 hout'
      refine ⟨r, ?_, ?_⟩
      · -- or_array_loop nums n out i = body = ok (cont (out1,c)) = loop out1 c = ok r
        rw [hbody]
        simp only [Std.pure_bind]
        exact hr_eq
      · -- r.val = out.val ++ pairsFrom nums.val i.val
        rw [hr_val, hout1val, pairsFrom_cons nums.val i.val hltlen, hcval]
        simp only [List.concat_eq_append, List.append_assoc, List.singleton_append]
    · -- base case: condition false, body returns done
      intro hnlen hn hn100 hout
      have hbnd : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
        have hb : UScalarTy.Usize.numBits = System.Platform.numBits := UScalarTy.Usize_numBits_eq
        rw [hb]
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have hge : ¬ ((⟨i.val + 1, hbnd⟩ : Usize)) < n := fun h =>
        hlt ((UScalar.lt_equiv _ _).mp h)
      have hbodydone : or_array_loop.body nums n out i = ok (done out) := by
        unfold or_array_loop.body
        rw [show (i + 1#usize) = Aeneas.Std.UScalar.add i (1#usize) from rfl,
          UScalar_add_eq i (1#usize) (by simpa using hbnd)]
        rw [Std.pure_bind]
        split
        · rename_i hc; exact absurd hc hge
        · simp only [Std.pure_bind]
      rw [hbodydone]
      have hnil : pairsFrom nums.val i.val = [] := by
        apply pairsFrom_nil
        rw [← hnlen]
        -- i.val + 1 ≥ n.val since ¬ (i.val+1 < n.val)
        by_contra hcontra
        push_neg at hcontra
        exact hlt hcontra
      refine ⟨out, ?_, ?_⟩
      · simp only [Std.pure_bind]
      · rw [hnil, List.append_nil]

end Aegis.OrArray.Proofs

end -- Proofs.OrArrayHelpers

/-!
# Specifications of `Aegis.OrArray.or_array`

LeetCode problem `bitwise-or-of-adjacent-elements`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.OrArray

namespace AegisSpec.OrArray

/-- The function returns a result r and len(r) = len(nums) - 1; moreover, for every i with 0 <= i < len(nums) - 1, r[i] = nums[i] | nums[i+1], where | is bitwise OR on 64-bit integers.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val := by
  have hlen_eq : (Slice.len nums).val = nums.val.length := rfl
  have hU32 : (U32.max : Nat) = 4294967295 := by
    rw [← UScalar.max_UScalarTy_U32_eq, UScalar.max_U32_eq]
  -- unfold or_array
  have hn2 : ¬ (Slice.len nums < 2#usize) := by
    intro h
    rw [UScalar.lt_equiv] at h
    rw [hlen_eq] at h
    have h2 : (2#usize).val = 2 := rfl
    rw [h2] at h
    omega
  -- get the loop result
  have hresult := Aegis.OrArray.Proofs.or_array_loop_result nums (Slice.len nums)
    (alloc.vec.Vec.new I64) (0#usize) rfl (by simp) (by rw [hlen_eq]; exact hmax) (by
      rw [show (alloc.vec.Vec.new I64).val.length = 0 from rfl, zero_add, hlen_eq, hU32]
      omega)
  obtain ⟨r, hr_eq, hr_val⟩ := hresult
  -- relate or_array to the loop
  have harr : or_array nums = or_array_loop nums (Slice.len nums)
      (alloc.vec.Vec.new I64) (0#usize) := by
    unfold or_array
    rw [if_neg hn2]
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [harr]; exact hr_eq
  · -- length
    rw [show r.val.length = (alloc.vec.Vec.new I64).val.length +
        (Proofs.pairsFrom nums.val 0).length from by
      rw [hr_val]; simp]
    rw [show (alloc.vec.Vec.new I64).val.length = 0 from rfl, zero_add]
    exact Proofs.pairsFrom_length nums.val (by omega)
  · -- elements
    intro i hi
    have hrval : r.val = Proofs.pairsFrom nums.val 0 := by
      rw [hr_val]; simp
    have hlen_r : r.val.length = nums.val.length - 1 := by
      rw [hr_val]; simp only [List.length_append]; rw [show (alloc.vec.Vec.new I64).val.length = 0 from rfl]; simp [Proofs.pairsFrom_length nums.val (by omega)]
    have hib : i < r.val.length := by rw [hlen_r]; exact hi
    have hbound : i < (Proofs.pairsFrom nums.val 0).length := by
      rw [Proofs.pairsFrom_length nums.val (by omega)]; exact hi
    have hi1 : i + 1 < nums.val.length := by omega
    have hgeq : r.val[i] = (Proofs.pairsFrom nums.val 0)[i]'hbound := by
      congr 1
    rw [hgeq, Proofs.pairsFrom_getElem nums.val i hi1 hbound]

theorem spec_1_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, len(r) = len(nums) - 1.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1 := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, 0 <= r[i] <= 127.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] >= nums[i] and r[i] >= nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] <= nums[i] + nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = 0 then r[i] = nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i+1] = 0 then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = nums[i+1] then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Let n = len(a) = len(b), and let i be any index with 0 <= i < n - 1. If a[i] = b[i] and a[i+1] = b[i+1], then whenever or_array(a) returns r_a and or_array(b) returns r_b, r_a[i] = r_b[i].
  Preconditions: For two slices a and b, both satisfy 2 <= len(a) = len(b) <= 100, and every entry of a and every entry of b lies in [0, 100]. -/
theorem spec_9 (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100) :
    ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100), ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val) := by
  sorry

/-- The function returns a result r (it does not fail) for every slice nums satisfying the precondition.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ r : alloc.vec.Vec I64, or_array nums = ok r := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ r : alloc.vec.Vec I64, or_array nums = ok r) := by
  sorry

end AegisSpec.OrArray
