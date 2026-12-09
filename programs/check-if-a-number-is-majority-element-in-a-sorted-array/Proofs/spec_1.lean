import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_1` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Code.LoopHelpers

open Aeneas Aeneas.Std Result
open Aegis.IsMajorityElement

namespace Aegis.IsMajorityElement

/-- occurrences of target at indices [i, n) in nums, computed in ℕ. -/
def occRI (nums : Slice Std.I64) (target : Std.I64) (n i : ℕ) : ℕ :=
  if i < n then (if nums.val[i]? = some target then 1 else 0) + occRI nums target n (i+1) else 0

/-- Reduction of a `loop` step whose body immediately returns `cont`. -/
theorem loop_body_cont_eq {α β : Type} (body : α → Result (ControlFlow α β))
    (x y : α) (h : body x = ok (ControlFlow.cont y)) :
    (do let r ← body x
        match r with
          | ControlFlow.cont z => loop body z
          | ControlFlow.done z => ok z) = loop body y := by
  rw [h]
  simp only [bind_ok]

/-- One unfolding step of the `loop` combinator. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x =
      (do let r ← body x
          match r with
            | ControlFlow.cont y => loop body y
            | ControlFlow.done y => ok y) := by
  rw [loop]
  rfl

/-- Adding `1` to a `Usize` succeeds when the result stays below the word size. -/
theorem add_one_val (a : Std.Usize) (h : a.val + 1 < 2 ^ (Std.UScalarTy.Usize).numBits) :
    a + 1#usize = ok (Aeneas.Std.UScalar.ofNatCore (a.val + 1) h) := by
  unfold Aeneas.Std.instHAddUScalarResult
  simp only [HAdd.hAdd]
  show a.add (1#usize) = _
  unfold Aeneas.Std.UScalar.add
  show Aeneas.Std.UScalar.tryMk _ _ = _
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  have hbound : Aeneas.Std.UScalar.check_bounds Std.UScalarTy.Usize (↑a + ↑(1#usize)) = true := by
    simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
    show a.val + (1#usize).val < 2 ^ (Std.UScalarTy.Usize).numBits
    have e : (1#usize).val = 1 := rfl
    rw [e]; exact h
  have key : (Aeneas.Std.UScalar.tryMkOpt Std.UScalarTy.Usize (↑a + ↑(1#usize)))
      = some (Aeneas.Std.UScalar.ofNatCore (↑a + ↑(1#usize)) h) := by
    unfold Aeneas.Std.UScalar.tryMkOpt; rw [dif_pos hbound]
  show Aeneas.Std.Result.ofOption (Aeneas.Std.UScalar.tryMkOpt _ _) _ = _
  rw [key, Aeneas.Std.Result.ofOption.eq_def]
  rfl

/-- One step of the majority-element loop body (when `i < n`). -/
theorem body_eq (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize) (h : i < n) :
    is_majority_element_loop.body nums target n c i =
      Std.bind (Slice.index_usize nums i)
        (fun i1 => Std.bind (if i1 = target then c + 1#usize else ok c)
          (fun count1 => Std.bind (i + 1#usize)
            (fun i2 => ok (ControlFlow.cont (count1, i2))))) := by
  unfold is_majority_element_loop.body
  rw [if_pos h]

/-- One step of the majority-element loop body (when `i ≥ n`). -/
theorem body_eq_neg (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize) (h : ¬ i < n) :
    is_majority_element_loop.body nums target n c i = ok (ControlFlow.done c) := by
  unfold is_majority_element_loop.body
  rw [if_neg h]

theorem word_bound : (2000 : ℕ) < 2 ^ (Std.UScalarTy.Usize).numBits := by
  have hb : (32:ℕ) ≤ Std.UScalarTy.Usize.numBits := by
    show (32:ℕ) ≤ System.Platform.numBits
    exact System.Platform.le_numBits
  calc (2000:ℕ) < 2^32 := by norm_num
    _ ≤ 2 ^ (Std.UScalarTy.Usize).numBits := Nat.pow_le_pow_right (by norm_num) hb

theorem loop_eq (nums : Slice Std.I64) (target : Std.I64) (n : Std.Usize)
    (hnlen : n.val = nums.val.length) (hn_le : n.val ≤ 1000) :
    ∀ (c i : Std.Usize) (hci : c.val ≤ i.val) (hn : i.val ≤ n.val)
      (hword : c.val + n.val < 2 ^ (Std.UScalarTy.Usize).numBits),
      ∃ r : Std.Usize,
        is_majority_element_loop nums target n c i = ok r ∧
          r.val = c.val + occRI nums target n.val i.val := by
  intro c i hci hn hword
  induction hd : n.val - i.val using Nat.strong_induction_on generalizing c i with
  | _ d ih =>
    subst hd
    by_cases hin : i.val < n.val
    · -- step case
      have hiu : i < n := hin
      have hlen : i.val < nums.val.length := by rw [← hnlen]; exact hin
      have hidx : Slice.index_usize nums i = ok ((nums.val[i.val]! : Std.I64)) := by
        unfold Slice.index_usize
        rw [show nums[i]? = some (nums.val[i.val]!) from by
          have h0 : (nums[i]? : Option Std.I64) = nums.val[i.val]? := rfl
          rw [h0, getElem?_pos nums.val i.val hlen]
          exact congrArg _ (getElem!_pos nums.val i.val hlen).symm]
      -- the next index value
      set j : Std.Usize := Aeneas.Std.UScalar.ofNatCore (i.val + 1)
        (by have := word_bound; omega) with hj
      have hjval : j.val = i.val + 1 := rfl
      have hcval : ∀ k (h : k < 2 ^ (Std.UScalarTy.Usize).numBits),
          (Aeneas.Std.UScalar.ofNatCore k h).val = k := fun _ _ => rfl
      have hjlt : n.val - (i.val + 1) < n.val - i.val := by omega
      have hcn : c.val + 1 ≤ i.val + 1 := by omega
      have hjn : i.val + 1 ≤ n.val := by omega
      have hwordc : (c.val + 1) + n.val < 2 ^ (Std.UScalarTy.Usize).numBits := by
        have := word_bound; omega
      -- key arithmetic relating occRI at i to occRI at i+1
      have hocc : occRI nums target n.val i.val =
          (if nums.val[i.val]? = some target then 1 else 0)
            + occRI nums target n.val (i.val + 1) := by
        conv_lhs => rw [occRI]
        rw [if_pos hin]
      -- condition: does target occur at index i?
      by_cases hcond : (nums.val[i.val]! : Std.I64) = target
      · -- target occurs: increment count
        have hbody : is_majority_element_loop.body nums target n c i
            = ok (ControlFlow.cont
                (Aeneas.Std.UScalar.ofNatCore (c.val + 1) (by omega), j)) := by
          rw [body_eq nums target n c i hiu, hidx, bind_ok]
          simp only [hcond, if_true]
          rw [add_one_val c (by omega), bind_ok, add_one_val i (by omega), bind_ok]
        have heq : (if nums.val[i.val]? = some target then (1:ℕ) else 0) = 1 := by
          rw [if_pos]
          have hval : (nums.val[i.val]? : Option Std.I64) = some (nums.val[i.val]!) := by
            rw [List.getElem?_eq_getElem hlen]
            exact congrArg _ (getElem!_pos nums.val i.val hlen).symm
          rw [hval, hcond]
        -- the loop step
        obtain ⟨r, hr, hrval⟩ := ih (n.val - (i.val + 1)) hjlt
          (Aeneas.Std.UScalar.ofNatCore (c.val + 1) (by omega)) j hcn hjn hwordc rfl
        have hstep : is_majority_element_loop nums target n c i = ok r := by
          show loop (fun (p : Std.Usize × Std.Usize) =>
              is_majority_element_loop.body nums target n p.1 p.2) (c, i) = ok r
          refine Eq.trans (loop_step _ (c, i)) ?_
          refine Eq.trans (loop_body_cont_eq
            (fun (p : Std.Usize × Std.Usize) =>
              is_majority_element_loop.body nums target n p.1 p.2) (c, i)
            (Aeneas.Std.UScalar.ofNatCore (c.val + 1) (by omega), j) hbody) hr
        refine ⟨r, hstep, ?_⟩
        have hv : r.val = (c.val + 1) + occRI nums target n.val (i.val + 1) := by
          rw [hrval, hjval, hcval]
        rw [hocc, heq]; omega
      · -- else: count unchanged
        have hbody : is_majority_element_loop.body nums target n c i
            = ok (ControlFlow.cont (c, j)) := by
          rw [body_eq nums target n c i hiu, hidx, bind_ok]
          simp only [hcond, if_false]
          rw [bind_ok, add_one_val i (by omega), bind_ok]
        have heq : (if nums.val[i.val]? = some target then (1:ℕ) else 0) = 0 := by
          rw [if_neg]
          intro hcontra
          apply hcond
          have hval : (nums.val[i.val]? : Option Std.I64) = some (nums.val[i.val]!) := by
            rw [List.getElem?_eq_getElem hlen]
            exact congrArg _ (getElem!_pos nums.val i.val hlen).symm
          rw [hval] at hcontra
          exact (Option.some.injEq _ _).mp hcontra
        obtain ⟨r, hr, hrval⟩ := ih (n.val - (i.val + 1)) hjlt c j (by rw [hjval]; omega) hjn (by omega) rfl
        have hstep : is_majority_element_loop nums target n c i = ok r := by
          show loop (fun (p : Std.Usize × Std.Usize) =>
              is_majority_element_loop.body nums target n p.1 p.2) (c, i) = ok r
          refine Eq.trans (loop_step _ (c, i)) ?_
          refine Eq.trans (loop_body_cont_eq
            (fun (p : Std.Usize × Std.Usize) =>
              is_majority_element_loop.body nums target n p.1 p.2) (c, i)
            (c, j) hbody) hr
        refine ⟨r, hstep, ?_⟩
        have hv : r.val = c.val + occRI nums target n.val (i.val + 1) := by
          rw [hrval, hjval]
        rw [hocc, heq]; omega
    · -- base case: i = n
      have hiu : ¬ i < n := fun hc => hin (by exact_mod_cast hc)
      refine ⟨c, ?_, ?_⟩
      · show loop (fun (p : Std.Usize × Std.Usize) =>
            is_majority_element_loop.body nums target n p.1 p.2) (c, i) = ok c
        rw [loop_step]
        simp only [body_eq_neg nums target n c i hiu, bind_ok]
      · have hocc : occRI nums target n.val i.val = 0 := by
          unfold occRI; rw [if_neg (by omega)]
        show c.val = c.val + occRI nums target n.val i.val
        rw [hocc]; omega

/-- `occRI` counts occurrences of `target` in the tail `nums.val.drop i`,
    when `n` is the length of the underlying array. -/
theorem occRI_eq_drop_countP (nums : Slice Std.I64) (target : Std.I64) (i : ℕ)
    (hi : i ≤ nums.val.length) :
    occRI nums target nums.val.length i
      = (nums.val.drop i).countP (fun x => decide (x = target)) := by
  induction hd : nums.val.length - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hd
    by_cases hin : i < nums.val.length
    · have hrec : occRI nums target nums.val.length i =
          (if nums.val[i]? = some target then 1 else 0)
            + occRI nums target nums.val.length (i + 1) := by
        conv_lhs => unfold occRI
        rw [if_pos hin]
      have hcons : nums.val.drop i = nums.val[i] :: nums.val.drop (i + 1) := by
        rw [← List.getElem_cons_drop hin]
      have hdrop : (nums.val.drop i).countP (fun x => decide (x = target))
          = (if nums.val[i] = target then 1 else 0)
            + (nums.val.drop (i + 1)).countP (fun x => decide (x = target)) := by
        rw [hcons, List.countP_cons]
        by_cases he : nums.val[i] = target
        · rw [if_pos (by simp [he]), if_pos he]; omega
        · rw [if_neg (by simp [he]), if_neg he]; omega
      have hcond : (if nums.val[i]? = some target then (1:ℕ) else 0)
          = (if nums.val[i] = target then 1 else 0) := by
        have hval : (nums.val[i]? : Option Std.I64) = some (nums.val[i]) := by
          rw [List.getElem?_eq_getElem hin]
        by_cases he : nums.val[i] = target
        · have hs : nums.val[i]? = some target := by rw [hval, he]
          rw [if_pos hs, if_pos he]
        · have hs : ¬ nums.val[i]? = some target := by
            rw [hval]; intro hc; exact he ((Option.some.injEq _ _).mp hc)
          rw [if_neg hs, if_neg he]
      have hle : i + 1 ≤ nums.val.length := by omega
      rw [hrec, hdrop, hcond, ih (nums.val.length - (i + 1)) (by omega) (i + 1) hle rfl]
    · have hzero : occRI nums target nums.val.length i = 0 := by
        unfold occRI; rw [if_neg (by omega)]
      have hnil : nums.val.drop i = [] := by
        have heqn : i = nums.val.length := by omega
        subst heqn
        exact List.drop_eq_nil_of_le le_rfl
      rw [hzero, hnil, List.countP_nil]

end Aegis.IsMajorityElement

end -- Aegis.IsMajorityElement.Code.LoopHelpers

/-!
# Specifications of `Aegis.IsMajorityElement.is_majority_element`

LeetCode problem `check-if-a-number-is-majority-element-in-a-sorted-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsMajorityElement

  def elems (nums : Slice Std.I64) : List ℤ := nums.val.map (fun x => x.val)

  def SortedUp (nums : Slice Std.I64) : Prop :=
    ∀ (i j : ℕ) (a b : ℤ), i ≤ j → (elems nums)[i]? = some a → (elems nums)[j]? = some b → a ≤ b

  def ElemsInRange (nums : Slice Std.I64) : Prop :=
    ∀ (i : ℕ) (a : ℤ), (elems nums)[i]? = some a → 1 ≤ a ∧ a ≤ 10 ^ 9

  def Occurs (nums : Slice Std.I64) (t : ℤ) : Prop :=
    ∃ i : ℕ, (elems nums)[i]? = some t

  def occCount (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (v = t))

  def countBelow (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (v < t))

  def countAbove (nums : Slice Std.I64) (t : ℤ) : ℕ :=
    (elems nums).countP (fun v => decide (t < v))

  def firstOcc? (nums : Slice Std.I64) (t : ℤ) : Option ℕ :=
    (List.range (elems nums).length).find? (fun i => decide ((elems nums)[i]? = some t))

  def lastOcc? (nums : Slice Std.I64) (t : ℤ) : Option ℕ :=
    (List.range (elems nums).length).reverse.find?
      (fun i => decide ((elems nums)[i]? = some t))

  /-- The function returns a result r (it does not fail) and r = true if and only if 2 * cnt > len(nums), where cnt is the number of indices i with 0 <= i < len(nums) such that nums[i] = target.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order (for all i, j with 0 <= i <= j < len(nums), nums[i] <= nums[j]); for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_1 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∃ r : Bool,
        Aegis.IsMajorityElement.is_majority_element nums target = ok r ∧
          (r = true ↔ 2 * occCount nums target.val > (elems nums).length) := by
    have hnlen : (Slice.len nums).val = nums.val.length := rfl
    have hlen_eq : (elems nums).length = nums.val.length := by
      simp [elems]
    have hn_le : (Slice.len nums).val ≤ 1000 := by
      rw [hnlen, ← hlen_eq]; exact hlen_le
    have hocc_count : occCount nums target.val
        = Aegis.IsMajorityElement.occRI nums target nums.val.length 0 := by
      rw [occCount, Aegis.IsMajorityElement.occRI_eq_drop_countP nums target 0 (Nat.zero_le _),
        List.drop_zero]
      rw [elems, List.countP_map]
      apply List.countP_congr
      intro x _
      simp only [Function.comp_apply]
      have hiff : ((x.val : ℤ) = target.val) ↔ (x = target) := by
        constructor
        · intro h; exact IScalar.val_eq_imp x target h
        · intro h; rw [h]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact hiff
    have hword : (0#usize).val + (Slice.len nums).val < 2 ^ (Std.UScalarTy.Usize).numBits := by
      have hb := Aegis.IsMajorityElement.word_bound
      have hl : (Slice.len nums).val ≤ 1000 := hn_le
      have hz : (0#usize).val = 0 := rfl
      omega
    obtain ⟨count, hcount_eq, hcount_val⟩ :=
      Aegis.IsMajorityElement.loop_eq nums target (Slice.len nums) hnlen hn_le
        0#usize 0#usize (le_refl 0) (Nat.zero_le _) hword
    -- the division `n / 2#usize` reduces definitionally to `ok (ofNatCore (n.val/2) _)`
    have hdiv : (Slice.len nums) / 2#usize
        = ok (Aeneas.Std.UScalar.ofNatCore ((Slice.len nums).val / 2)
            (by have hb := Aegis.IsMajorityElement.word_bound; omega)) := rfl
    refine ⟨decide (count.val > (Slice.len nums).val / 2), ?_, ?_⟩
    · show Aegis.IsMajorityElement.is_majority_element nums target = _
      have hbody : Aegis.IsMajorityElement.is_majority_element nums target
          = ok (decide (count > Aeneas.Std.UScalar.ofNatCore ((Slice.len nums).val / 2)
              (by have hb := Aegis.IsMajorityElement.word_bound; omega))) := by
        have heq : Aegis.IsMajorityElement.is_majority_element nums target
            = @Aeneas.Std.bind _ _
                (Aegis.IsMajorityElement.is_majority_element_loop nums target (Slice.len nums)
                  0#usize 0#usize)
                (fun count => @Aeneas.Std.bind _ _
                  ((Slice.len nums) / 2#usize)
                  (fun i => ok (decide (count > i)))) := rfl
        rw [heq, hcount_eq, bind_ok, hdiv, bind_ok]
      rw [hbody]
      congr 1
    · have hlen : (elems nums).length = (Slice.len nums).val := by
        rw [hlen_eq, hnlen]
      have hcval : count.val = Aegis.IsMajorityElement.occRI nums target nums.val.length 0 := by
        have h0 : (0#usize).val = 0 := rfl
        have hnle : (Slice.len nums).val = nums.val.length := hnlen
        rw [hcount_val, h0, hnle]; omega
      rw [hocc_count, hlen, ← hcval]
      show (decide (count.val > (Slice.len nums).val / 2) = true) ↔ _
      rw [decide_eq_true_eq]
      omega

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∃ r : Bool,
          Aegis.IsMajorityElement.is_majority_element nums target = ok r ∧
            (r = true ↔ 2 * occCount nums target.val > (elems nums).length)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then nums[len(nums)/2] = target, where len(nums)/2 denotes integer division (floor).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_2 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        (elems nums)[(elems nums).length / 2]? = some target.val := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          (elems nums)[(elems nums).length / 2]? = some target.val) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then there exists an index i with 0 <= i < len(nums) such that nums[i] = target.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_3 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        Occurs nums target.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          Occurs nums target.val) := by
    sorry

  /-- For any two inputs (nums1, target) and (nums2, target) satisfying the preconditions, if len(nums1) = len(nums2) and the number of occurrences of target in nums1 equals the number of occurrences of target in nums2, then whenever the function returns results r1 for the first input and r2 for the second, r1 = r2.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_4 (nums1 nums2 : Slice Std.I64) (target : Std.I64)
      (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
      (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
      (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
      (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
      (hlen_eq : (elems nums1).length = (elems nums2).length)
      (hcount_eq : occCount nums1 target.val = occCount nums2 target.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = r2 := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64) (target : Std.I64)
        (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
        (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
        (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
        (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
        (hlen_eq : (elems nums1).length = (elems nums2).length)
        (hcount_eq : occCount nums1 target.val = occCount nums2 target.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = r2) := by
    sorry

  /-- For any two inputs (nums1, target) and (nums2, target) satisfying the preconditions with len(nums1) = len(nums2), if the number of occurrences of target in nums1 is less than or equal to the number of occurrences of target in nums2, then whenever the function returns r1 for the first and r2 for the second, r1 = true implies r2 = true.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_5 (nums1 nums2 : Slice Std.I64) (target : Std.I64)
      (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
      (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
      (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
      (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
      (hlen_eq : (elems nums1).length = (elems nums2).length)
      (hcount_le : occCount nums1 target.val ≤ occCount nums2 target.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = true →
            r2 = true := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums1 nums2 : Slice Std.I64) (target : Std.I64)
        (hlen1_pos : 1 ≤ (elems nums1).length) (hlen1_le : (elems nums1).length ≤ 1000)
        (hsorted1 : SortedUp nums1) (hrange1 : ElemsInRange nums1)
        (hlen2_pos : 1 ≤ (elems nums2).length) (hlen2_le : (elems nums2).length ≤ 1000)
        (hsorted2 : SortedUp nums2) (hrange2 : ElemsInRange nums2)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9)
        (hlen_eq : (elems nums1).length = (elems nums2).length)
        (hcount_le : occCount nums1 target.val ≤ occCount nums2 target.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums1 target = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums2 target = ok r2 → r1 = true →
              r2 = true) := by
    sorry

  /-- Whenever the function returns a result r, if target occurs in nums, let f be the smallest index with 0 <= f < len(nums) and nums[f] = target, and let l be the largest index with 0 <= l < len(nums) and nums[l] = target. Then r = true if and only if 2 * (l - f + 1) > len(nums). If target does not occur in nums, then r = false.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_6 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r →
        (∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
            lastOcc? nums target.val = some hi →
              (r = true ↔ 2 * (hi - lo + 1) > (elems nums).length)) ∧
          (¬ Occurs nums target.val → r = false) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r →
          (∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
              lastOcc? nums target.val = some hi →
                (r = true ↔ 2 * (hi - lo + 1) > (elems nums).length)) ∧
            (¬ Occurs nums target.val → r = false)) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then for every value v with v != target, the number of occurrences of v in nums is strictly less than the number of occurrences of target in nums.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_7 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        ∀ v : ℤ, v ≠ target.val → occCount nums v < occCount nums target.val := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          ∀ v : ℤ, v ≠ target.val → occCount nums v < occCount nums target.val) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then if f is the smallest index with 0 <= f < len(nums) and nums[f] = target, and l is the largest index with 0 <= l < len(nums) and nums[l] = target, we have f <= len(nums)/2 <= l, where len(nums)/2 denotes integer division (floor).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_8 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        ∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
          lastOcc? nums target.val = some hi →
            lo ≤ (elems nums).length / 2 ∧ (elems nums).length / 2 ≤ hi := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          ∀ (lo hi : ℕ), firstOcc? nums target.val = some lo →
            lastOcc? nums target.val = some hi →
              lo ≤ (elems nums).length / 2 ∧ (elems nums).length / 2 ≤ hi) := by
    sorry

  /-- For any nums satisfying the preconditions, and any two distinct values target1 and target2 in [1, 10^9], whenever the function returns r1 for (nums, target1) and r2 for (nums, target2), if r1 = true then r2 = false.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target1, target2 <= 10^9; target1 != target2. -/
  theorem spec_9 (nums : Slice Std.I64) (target1 target2 : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget1_pos : 1 ≤ target1.val) (htarget1_le : target1.val ≤ 10 ^ 9)
      (htarget2_pos : 1 ≤ target2.val) (htarget2_le : target2.val ≤ 10 ^ 9)
      (hne : target1.val ≠ target2.val) :
      ∀ r1 r2 : Bool,
        Aegis.IsMajorityElement.is_majority_element nums target1 = ok r1 →
          Aegis.IsMajorityElement.is_majority_element nums target2 = ok r2 → r1 = true →
            r2 = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice Std.I64) (target1 target2 : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget1_pos : 1 ≤ target1.val) (htarget1_le : target1.val ≤ 10 ^ 9)
        (htarget2_pos : 1 ≤ target2.val) (htarget2_le : target2.val ≤ 10 ^ 9)
        (hne : target1.val ≠ target2.val), ∀ r1 r2 : Bool,
          Aegis.IsMajorityElement.is_majority_element nums target1 = ok r1 →
            Aegis.IsMajorityElement.is_majority_element nums target2 = ok r2 → r1 = true →
              r2 = false) := by
    sorry

  /-- Whenever the function returns a result r, if r = true, then the number of indices i with 0 <= i < len(nums) and nums[i] < target is strictly less than len(nums)/2, and the number of indices i with 0 <= i < len(nums) and nums[i] > target is strictly less than len(nums)/2. Equivalently, twice each of these counts is strictly less than len(nums).
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem spec_10 (nums : Slice Std.I64) (target : Std.I64)
      (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
      (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
      (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9) :
      ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
        2 * countBelow nums target.val < (elems nums).length ∧
          2 * countAbove nums target.val < (elems nums).length := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice Std.I64) (target : Std.I64)
        (hlen_pos : 1 ≤ (elems nums).length) (hlen_le : (elems nums).length ≤ 1000)
        (hsorted : SortedUp nums) (hrange : ElemsInRange nums)
        (htarget_pos : 1 ≤ target.val) (htarget_le : target.val ≤ 10 ^ 9), ∀ r : Bool, Aegis.IsMajorityElement.is_majority_element nums target = ok r → r = true →
          2 * countBelow nums target.val < (elems nums).length ∧
            2 * countAbove nums target.val < (elems nums).length) := by
    sorry

  theorem elems_length (nums : Slice Std.I64) : (elems nums).length = Slice.length nums := by
    simp [elems]

  end AegisSpec.IsMajorityElement
