import Aegis.IsMajorityElement.Code.Funs

/-
Proof of `spec_5` (check-if-a-number-is-majority-element-in-a-sorted-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsMajorityElement.Code.Loop

open Aeneas Aeneas.Std Result
namespace Aegis.IsMajorityElement

/-! ### Foundational UScalar / Aeneas helpers -/

theorem cMax_eq : UScalar.cMax UScalarTy.Usize = 4294967295 := by decide

theorem ofNat_val (m : ℕ) (h : m ≤ UScalar.cMax UScalarTy.Usize) : (UScalar.ofNat m h).val = m := rfl

theorem ofNat_congr {m₁ m₂ : ℕ} (h₁ : m₁ ≤ UScalar.cMax UScalarTy.Usize)
    (h₂ : m₂ ≤ UScalar.cMax UScalarTy.Usize) (h : m₁ = m₂) :
    UScalar.ofNat m₁ h₁ = UScalar.ofNat m₂ h₂ := by
  subst h; rfl

theorem numBits_ge_32 : 32 ≤ UScalarTy.Usize.numBits := by
  have heq : UScalarTy.Usize.numBits = (System.Platform.getNumBits ()).val := rfl
  rw [heq]
  rcases (System.Platform.getNumBits ()).2 with h | h <;> omega

theorem check_bounds_small (m : ℕ) (h : m ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.check_bounds UScalarTy.Usize m = true := by
  rw [decide_eq_true_eq]
  have hb : m < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := numBits_ge_32
    have hle : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32
    have hcm : m < 2 ^ 32 := by have := cMax_eq; omega
    omega
  exact hb

theorem tryMk_eq_ok (m : ℕ) (h : m ≤ UScalar.cMax UScalarTy.Usize) :
    UScalar.tryMk UScalarTy.Usize m = ok (UScalar.ofNat m h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [check_bounds_small m h, dif_pos]
  rfl

theorem add_one_r (x : Std.Usize) (hx : x.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    (x + 1#usize : Result Std.Usize) = ok (UScalar.ofNat (x.val + 1) hx) := by
  show (UScalar.tryMk UScalarTy.Usize (x.val + 1) : Result Std.Usize) = _
  exact tryMk_eq_ok _ hx

theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x = body x >>= fun r => match r with
      | ControlFlow.cont x => loop body x | ControlFlow.done x => ok x := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-! ### Slice helpers -/

theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (v : Std.I64)
    (hv : nums.val[i.val]? = some v) : nums.index_usize i = ok v := by
  unfold Slice.index_usize
  conv_lhs => rw [show nums[i]? = nums.val[i.val]? from rfl]
  rw [hv]

theorem len_val (nums : Slice Std.I64) : (Slice.len nums).val = nums.val.length := rfl

/-! ### Body step -/

theorem body_step_found (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
    (hlt : i < n) (v : Std.I64) (hv : nums.index_usize i = ok v) (hvt : v = target)
    (hc : c.val + 1 ≤ UScalar.cMax UScalarTy.Usize) (hi : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    is_majority_element_loop.body nums target n c i
      = ok (ControlFlow.cont
          (UScalar.ofNat (c.val + 1) hc, UScalar.ofNat (i.val + 1) hi)) := by
  unfold is_majority_element_loop.body
  rw [if_pos hlt, hv]
  simp only [bind_ok, if_pos hvt]
  rw [add_one_r c hc, add_one_r i hi]
  simp only [bind_ok]

theorem body_step_miss (nums : Slice Std.I64) (target : Std.I64) (n c i : Std.Usize)
    (hlt : i < n) (v : Std.I64) (hv : nums.index_usize i = ok v) (hvt : ¬ v = target)
    (hi : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize) :
    is_majority_element_loop.body nums target n c i
      = ok (ControlFlow.cont (c, UScalar.ofNat (i.val + 1) hi)) := by
  unfold is_majority_element_loop.body
  rw [if_pos hlt, hv]
  simp only [bind_ok, if_neg hvt]
  rw [add_one_r i hi]
  simp only [bind_ok]

/-! ### Counter definition -/

/-- Number of indices `a ≤ j < b` with `l[j] = t` (using `getD` defaults). -/
def cntT (l : List Std.I64) (t : Std.I64) (a b : ℕ) : ℕ :=
  if h : a < b then (if l.getD a default = t then 1 else 0) + cntT l t (a + 1) b else 0

theorem cntT_zero (l : List Std.I64) (t : Std.I64) (a : ℕ) :
    cntT l t a a = 0 := by
  unfold cntT; rw [dif_neg (lt_irrefl a)]

theorem cntT_step (l : List Std.I64) (t : Std.I64) (a b : ℕ) (h : a < b) :
    cntT l t a b = (if l.getD a default = t then 1 else 0) + cntT l t (a + 1) b := by
  conv_lhs => unfold cntT; rw [dif_pos h]

/-- `cntT` over the range `[a, b)` counts the elements of the sublist
    `l[a : b]` equal to `t`. -/
theorem cntT_range (l : List Std.I64) (t : Std.I64) :
    ∀ (a b : ℕ), a ≤ b → b ≤ l.length →
      cntT l t a b = ((l.drop a).take (b - a)).countP (fun x => decide (x = t)) := by
  -- strong induction on the gap `b - a`
  intro a b
  induction hn : b - a using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    intro hab hb
    rcases Nat.lt_or_ge a b with hlt | hge
    · -- a < b, use the step
      have halt : a < l.length := lt_of_lt_of_le hlt hb
      rw [cntT_step l t a b hlt]
      have hgap : b - (a + 1) < n := by omega
      rw [ih (b - (a + 1)) hgap (a + 1) b rfl (by omega) hb]
      have hdrop : l.drop a = l[a] :: l.drop (a + 1) := List.drop_eq_getElem_cons halt
      have hgetD : l.getD a default = l[a] := List.getD_eq_getElem l default halt
      rw [← hn]
      have hbeq : b - a = (b - (a + 1)) + 1 := by omega
      rw [hbeq, hdrop, List.take_succ_cons, List.countP_cons, hgetD]
      simp only [decide_eq_true_eq]
      omega
    · -- a = b, empty range
      have ha : a = b := by omega
      subst ha
      rw [cntT_zero]
      have hn0 : n = 0 := by omega
      subst hn0
      simp

/-- Full-range count: `cntT` over the whole list equals `countP`. -/
theorem cntT_full (l : List Std.I64) (t : Std.I64) :
    cntT l t 0 l.length = l.countP (fun x => decide (x = t)) := by
  have h := cntT_range l t 0 l.length (Nat.zero_le _) le_rfl
  simpa using h

/-! ### Loop characterization -/

theorem loop_char_aux (nums : Slice Std.I64) (target : Std.I64) :
    ∀ (k : ℕ) (c i n : Std.Usize) (hbound : c.val + cntT nums.val target i.val n.val
        ≤ UScalar.cMax UScalarTy.Usize),
      n.val - i.val = k → i.val ≤ n.val → n.val ≤ nums.val.length →
      nums.val.length ≤ UScalar.cMax UScalarTy.Usize →
      is_majority_element_loop nums target n c i
        = ok (UScalar.ofNat (c.val + cntT nums.val target i.val n.val) hbound) := by
  intro k
  induction k with
  | zero =>
    intro c i n hbound hik hin hlen hlen_cmax
    have hi : i.val = n.val := by omega
    have hcnt : cntT nums.val target i.val n.val = 0 := by
      rw [← hi]; exact cntT_zero _ _ _
    unfold is_majority_element_loop
    rw [loop_unfold]
    have hnlt : ¬ (i < n) := by
      rw [UScalar.lt_equiv]; omega
    dsimp only
    unfold is_majority_element_loop.body
    rw [if_neg hnlt]
    rw [bind_tc_ok]
    show ok c = ok (UScalar.ofNat (c.val + cntT nums.val target i.val n.val) hbound)
    congr 1
    simp only [hcnt, Nat.add_zero]
    exact (UScalar.ofNat_self_val c _).symm
  | succ k ih =>
    intro c i n hbound hik hin hlen hlen_cmax
    have hlt : i < n := by
      rw [UScalar.lt_equiv]; omega
    have hinl : i.val < nums.val.length := lt_of_lt_of_le (by omega) hlen
    -- index value
    set v : Std.I64 := nums.val[i.val] with hv_def
    have hidx : nums.val[i.val]? = some v := by
      rw [List.getElem?_eq_getElem hinl]
    have hiv : nums.index_usize i = ok v := index_usize_eq nums i v hidx
    -- bit value at position i
    have hbit : cntT nums.val target i.val n.val
        = (if nums.val.getD i.val default = target then 1 else 0)
          + cntT nums.val target (i.val + 1) n.val :=
      cntT_step nums.val target i.val n.val (by omega)
    -- index bound
    have hi1 : i.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
    -- unfold the loop
    unfold is_majority_element_loop
    rw [loop_unfold]
    dsimp only
    by_cases hvt : v = target
    · -- target found
      have hbit1 : nums.val.getD i.val default = target := by
        have hge : nums.val.getD i.val default = v := by
          rw [List.getD_eq_getElem _ _ hinl]
        rw [hge]; exact hvt
      rw [if_pos hbit1] at hbit
      have hc1 : c.val + 1 ≤ UScalar.cMax UScalarTy.Usize := by omega
      have hbs := body_step_found nums target n c i hlt v hiv hvt hc1 hi1
      rw [hbs, bind_tc_ok]
      show loop (fun x => is_majority_element_loop.body nums target n x.1 x.2)
            (UScalar.ofNat (c.val + 1) hc1, UScalar.ofNat (i.val + 1) hi1) = _
      have hnew : (UScalar.ofNat (c.val + 1) hc1).val
            + cntT nums.val target (UScalar.ofNat (i.val + 1) hi1).val n.val
            ≤ UScalar.cMax UScalarTy.Usize := by
        show c.val + 1 + cntT nums.val target (i.val + 1) n.val ≤ _
        omega
      have hkey := ih (UScalar.ofNat (c.val + 1) hc1) (UScalar.ofNat (i.val + 1) hi1) n hnew
        (by show n.val - (i.val + 1) = k; omega) (by show i.val + 1 ≤ n.val; omega) hlen
        hlen_cmax
      rw [show loop (fun x => is_majority_element_loop.body nums target n x.1 x.2)
            (UScalar.ofNat (c.val + 1) hc1, UScalar.ofNat (i.val + 1) hi1)
          = is_majority_element_loop nums target n (UScalar.ofNat (c.val + 1) hc1)
              (UScalar.ofNat (i.val + 1) hi1) from rfl, hkey]
      have hval : (UScalar.ofNat (c.val + 1) hc1).val
            + cntT nums.val target (UScalar.ofNat (i.val + 1) hi1).val n.val
            = c.val + cntT nums.val target i.val n.val := by
        show c.val + 1 + cntT nums.val target (i.val + 1) n.val
            = c.val + cntT nums.val target i.val n.val
        omega
      exact congrArg ok (ofNat_congr hnew hbound hval)
    · -- target not found
      have hne : nums.val.getD i.val default ≠ target := by
        have hge : nums.val.getD i.val default = v := by rw [List.getD_eq_getElem _ _ hinl]
        rw [hge]; exact hvt
      rw [if_neg hne] at hbit
      have hbs := body_step_miss nums target n c i hlt v hiv hvt hi1
      rw [hbs, bind_tc_ok]
      show loop (fun x => is_majority_element_loop.body nums target n x.1 x.2)
            (c, UScalar.ofNat (i.val + 1) hi1) = _
      have hnew : c.val + cntT nums.val target (UScalar.ofNat (i.val + 1) hi1).val n.val
            ≤ UScalar.cMax UScalarTy.Usize := by
        show c.val + cntT nums.val target (i.val + 1) n.val ≤ _
        omega
      have hkey := ih c (UScalar.ofNat (i.val + 1) hi1) n hnew
        (by show n.val - (i.val + 1) = k; omega) (by show i.val + 1 ≤ n.val; omega) hlen
        hlen_cmax
      rw [show loop (fun x => is_majority_element_loop.body nums target n x.1 x.2)
            (c, UScalar.ofNat (i.val + 1) hi1)
          = is_majority_element_loop nums target n c (UScalar.ofNat (i.val + 1) hi1) from rfl,
          hkey]
      have hval : c.val + cntT nums.val target (UScalar.ofNat (i.val + 1) hi1).val n.val
            = c.val + cntT nums.val target i.val n.val := by
        show c.val + cntT nums.val target (i.val + 1) n.val
            = c.val + cntT nums.val target i.val n.val
        omega
      exact congrArg ok (ofNat_congr hnew hbound hval)

/-- `cntT` never exceeds the number of indices in range. -/
theorem cntT_le (l : List Std.I64) (t : Std.I64) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l.length) :
    cntT l t a b ≤ b - a := by
  rw [cntT_range l t a b hab hb]
  calc ((l.drop a).take (b - a)).countP (fun x => decide (x = t))
      ≤ ((l.drop a).take (b - a)).length := List.countP_le_length
    _ ≤ b - a := List.length_take_le _ _

/-- Characterization of the loop: it returns `ok` of the Usize encoding the
    number of occurrences of `target` in `nums`. -/
theorem is_majority_element_eq_count (nums : Slice Std.I64) (target : Std.I64)
    (hlen_cmax : nums.val.length ≤ UScalar.cMax UScalarTy.Usize) :
    is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize
      = ok (UScalar.ofNat (nums.val.countP (fun x => decide (x = target)))
          (by
            have hle : nums.val.countP (fun x => decide (x = target)) ≤ nums.val.length :=
              List.countP_le_length
            exact le_trans hle hlen_cmax)) := by
  set mc : ℕ := nums.val.countP (fun x => decide (x = target)) with hmc
  have hv0 : (0#usize : Std.Usize).val = 0 := rfl
  have hbound : (0#usize).val + cntT nums.val target (0#usize).val (Slice.len nums).val
      ≤ UScalar.cMax UScalarTy.Usize := by
    show 0 + cntT nums.val target 0 nums.val.length ≤ _
    have hle : cntT nums.val target 0 nums.val.length ≤ nums.val.length :=
      cntT_le nums.val target 0 nums.val.length (Nat.zero_le _) le_rfl
    omega
  have key := loop_char_aux nums target ((Slice.len nums).val - 0)
    (0#usize) (0#usize) (Slice.len nums) hbound
    (by rw [hv0])
    (by rw [hv0]; exact Nat.zero_le _)
    (by exact len_val nums ▸ le_rfl)
    hlen_cmax
  have hcnt : cntT nums.val target 0 nums.val.length = mc := by
    rw [hmc, cntT_full]
  have hval : (0#usize).val + cntT nums.val target (0#usize).val (Slice.len nums).val = mc := by
    show 0 + cntT nums.val target 0 nums.val.length = mc
    rw [hcnt, Nat.zero_add]
  rw [key]
  exact congrArg ok (ofNat_congr hbound _ hval)

/-- The monadic division of a `UScalar` by a constant reduces to `ok` of the
natural-number division of the underlying values. -/
theorem uscalar_div_eq (n : UScalar UScalarTy.Usize)
    (h : (n.val / 2) ≤ UScalar.cMax UScalarTy.Usize) :
    (n / 2#usize : Result (UScalar UScalarTy.Usize)) =
      ok (UScalar.ofNat (n.val / 2) h) := by
  have hd : (n / 2#usize : Result (UScalar UScalarTy.Usize)) =
      ok (UScalar.mk (@BitVec.udiv UScalarTy.Usize.numBits n.bv (2#usize : UScalar UScalarTy.Usize).bv)) := rfl
  rw [hd]
  congr 1

/-- Characterization of the full function. -/
theorem is_majority_element_eq (nums : Slice Std.I64) (target : Std.I64)
    (hlen_cmax : nums.val.length ≤ UScalar.cMax UScalarTy.Usize) :
    Aegis.IsMajorityElement.is_majority_element nums target
      = ok (decide (nums.val.countP (fun x => decide (x = target))
          > (Slice.len nums).val / 2)) := by
  unfold Aegis.IsMajorityElement.is_majority_element
  have key : is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize
      = ok (UScalar.ofNat (nums.val.countP (fun x => decide (x = target)))
          (le_trans List.countP_le_length hlen_cmax)) :=
    is_majority_element_eq_count nums target hlen_cmax
  show ((is_majority_element_loop nums target (Slice.len nums) 0#usize 0#usize >>= fun count =>
        ((Slice.len nums) / 2#usize >>= fun i =>
          ok (decide (count > i))))) = _
  rw [key]
  show (ok (UScalar.ofNat (nums.val.countP (fun x => decide (x = target)))
          (le_trans List.countP_le_length hlen_cmax)) >>= fun count =>
        ((Slice.len nums) / 2#usize >>= fun i =>
          ok (decide (count > i)))) = _
  rw [bind_tc_ok]
  rw [uscalar_div_eq (Slice.len nums)
    (by rw [len_val]; omega)]
  rw [bind_tc_ok]
  rfl

end Aegis.IsMajorityElement

end -- Aegis.IsMajorityElement.Code.Loop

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
    sorry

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

  theorem elems_length (nums : Slice Std.I64) : (elems nums).length = Slice.length nums := by
    simp [elems]

  /-- For any two inputs (nums1, target) and (nums2, target) satisfying the preconditions with len(nums1) = len(nums2), if the number of occurrences of target in nums1 is less than or equal to the number of occurrences of target in nums2, then whenever the function returns r1 for the first and r2 for the second, r1 = true implies r2 = true.
    Preconditions: 1 <= len(nums) <= 1000; nums is sorted in non-decreasing order; for all i with 0 <= i < len(nums), 1 <= nums[i] <= 10^9; 1 <= target <= 10^9. -/
  theorem count_eq_occCount (nums : Slice Std.I64) (target : Std.I64) :
      nums.val.countP (fun x => decide (x = target)) = occCount nums target.val := by
    unfold occCount elems
    rw [List.countP_map]
    congr 1
    funext x
    simp only [Function.comp]
    congr 1
    exact propext IScalar.val_eq_imp_iff

  theorem len_val_eq_elems_length (nums : Slice Std.I64) :
      (Slice.len nums).val = (elems nums).length := by
    rw [elems_length]
    rfl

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
    intro r1 r2 h1 h2 hr1
    -- bounds
    have hcmax1 : nums1.val.length ≤ UScalar.cMax UScalarTy.Usize := by
      have heq : (elems nums1).length = nums1.val.length := by rw [elems_length]
      have hcm : UScalar.cMax UScalarTy.Usize = 4294967295 := Aegis.IsMajorityElement.cMax_eq
      omega
    have hcmax2 : nums2.val.length ≤ UScalar.cMax UScalarTy.Usize := by
      have heq : (elems nums2).length = nums2.val.length := by rw [elems_length]
      have hcm : UScalar.cMax UScalarTy.Usize = 4294967295 := Aegis.IsMajorityElement.cMax_eq
      omega
    -- characterize both calls
    have eq1 := Aegis.IsMajorityElement.is_majority_element_eq nums1 target hcmax1
    have eq2 := Aegis.IsMajorityElement.is_majority_element_eq nums2 target hcmax2
    rw [h1] at eq1
    rw [h2] at eq2
    -- r1 = decide (count1 > len1/2)
    simp only [Result.ok.injEq] at eq1 eq2
    have hr1eq : r1 = decide (nums1.val.countP (fun x => decide (x = target))
        > (Slice.len nums1).val / 2) := eq1
    have hr2eq : r2 = decide (nums2.val.countP (fun x => decide (x = target))
        > (Slice.len nums2).val / 2) := eq2
    -- translate counts and lengths
    have hc1 : nums1.val.countP (fun x => decide (x = target)) = occCount nums1 target.val :=
      count_eq_occCount nums1 target
    have hc2 : nums2.val.countP (fun x => decide (x = target)) = occCount nums2 target.val :=
      count_eq_occCount nums2 target
    have hl1 : (Slice.len nums1).val = (elems nums1).length := len_val_eq_elems_length nums1
    have hl2 : (Slice.len nums2).val = (elems nums2).length := len_val_eq_elems_length nums2
    -- from r1 = true
    rw [hr1eq] at hr1
    have hgt1 : nums1.val.countP (fun x => decide (x = target)) > (Slice.len nums1).val / 2 :=
      of_decide_eq_true hr1
    -- now derive count2 > len2/2
    rw [hc1, hl1] at hgt1
    rw [hc2, hl2] at hr2eq
    have hlen2 : (elems nums2).length = (elems nums1).length := hlen_eq.symm
    have hgt2 : occCount nums2 target.val > (elems nums2).length / 2 := by
      rw [hlen2]; omega
    rw [hr2eq]
    exact decide_eq_true_iff.mpr hgt2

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

  end AegisSpec.IsMajorityElement
