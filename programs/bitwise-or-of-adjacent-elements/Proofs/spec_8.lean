import Aegis.OrArray.Code.Funs

/-
Proof of `spec_8` (bitwise-or-of-adjacent-elements).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.OrArray.Code.Char

/-!
# Characterization of `or_array_loop`

Helper lemmas computing the result of the loop that underlies `or_array`.
-/

open Aeneas Aeneas.Std Result
open Aegis.OrArray

namespace Aegis.OrArray

/-- Pushing an element onto a vector succeeds (as long as the resulting length
is below `Usize.max`) and appends the element. -/
theorem push_ok {α : Type u} (v : alloc.vec.Vec α) (a : α)
    (h : (v.val.length + 1) ≤ Usize.max) :
    ∃ w : alloc.vec.Vec α, v.push a = ok w ∧ w.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push
  rw [dif_pos ?cond]
  · refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append]
  · rw [Bool.or_eq_true]
    right
    exact decide_eq_true_eq.mpr h

/-- Unfolding one step of the loop. -/
theorem or_array_loop_step (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64)
    (i : Usize) :
    or_array_loop nums n out i = (do
      let r ← or_array_loop.body nums n out i
      match r with
      | .cont x => or_array_loop nums n x.1 x.2
      | .done x => ok x) := by
  conv_lhs => rw [or_array_loop, Aeneas.Std.loop]
  dsimp only
  congr 1
  funext r
  rcases r with ⟨x⟩ | ⟨x⟩ <;> rfl

theorem index_ok (v : Slice I64) (i : Nat) (hbit : i < 2 ^ (UScalarTy.Usize).numBits) (h : i < v.val.length) :
    v.index_usize ⟨i, hbit⟩ = ok v.val[i] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq]
  have key := List.getElem?_eq_getElem (l := v.val) h
  rw [show ((({ toFin := ⟨i, hbit⟩ }#uscalar) : Usize) : ℕ) = i from rfl]
  rw [key]

theorem index_ok' (v : Slice I64) (j : Usize) (h : (j:Nat) < v.val.length) :
    v.index_usize j = ok v.val[(j:Nat)] := by
  have := index_ok v (j:Nat) (UScalar.hmax j) h
  exact this

theorem succ_ok (i : Usize) (h : (i:Nat) + 1 < 2 ^ (UScalarTy.Usize).numBits) :
    (i + 1#usize : Result Usize) = ok ⟨(i:Nat)+1, h⟩ := by
  show UScalar.add i (1#usize) = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt UScalar.check_bounds
  simp only [decide_eq_true_eq]
  have hb : (i:Nat) + (↑(1#usize) : ℕ) < 2 ^ (UScalarTy.Usize).numBits := by simpa using h
  rw [dif_pos hb]
  show Result.ofOption (some _) _ = _
  rfl

/-- One iteration of the body, when the loop index advances. -/
theorem or_array_loop_body_step (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64)
    (i : Usize) (hn : (i:Nat) + 1 < n.val)
    (hin : (i:Nat) < nums.val.length)
    (hin1 : (i:Nat) + 1 < nums.val.length)
    (hp : (out.val.length + 1) ≤ Usize.max) :
    ∃ (w : alloc.vec.Vec I64) (j : Usize),
      w.val = out.val ++ [nums.val[(i:Nat)]'hin ||| nums.val[(i:Nat)+1]'hin1] ∧
      j.val = (i:Nat) + 1 ∧
      or_array_loop.body nums n out i = ok (ControlFlow.cont (w, j)) := by
  have hnbit : n.val < 2 ^ (UScalarTy.Usize).numBits := UScalar.hmax n
  have hsucc : (i + 1#usize : Result Usize) = ok (⟨(i:Nat)+1, lt_trans hn hnbit⟩ : Usize) :=
    succ_ok i (lt_trans hn hnbit)
  have hjlt : (⟨(i:Nat)+1, lt_trans hn hnbit⟩ : Usize) < n := by
    show (i:Nat) + 1 < n.val; exact hn
  unfold or_array_loop.body
  rw [hsucc, bind_ok, if_pos hjlt]
  rw [index_ok' nums i hin,
      index_ok' nums (⟨(i:Nat)+1, lt_trans hn hnbit⟩ : Usize) hin1]
  simp only [bind_ok, lift]
  obtain ⟨w, hpush, hwval⟩ := push_ok out (nums.val[(i:Nat)]'hin ||| nums.val[(i:Nat)+1]'hin1) hp
  refine ⟨w, (⟨(i:Nat)+1, lt_trans hn hnbit⟩ : Usize), ?_, rfl, ?_⟩
  · exact hwval
  · exact hpush ▸ (bind_ok (f := fun out1 => ok (ControlFlow.cont (out1, (⟨(i:Nat)+1, lt_trans hn hnbit⟩ : Usize)))) (x := w))

/-- `101 ≤ Usize.max`, since the address bus is at least 8 bits wide. -/
theorem ten_le_umax : (101 : ℕ) ≤ Usize.max := by
  rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def,
      Aeneas.Std.UScalarTy.USize.numBits_eq]
  have h8 := System.Platform.eight_le_numBits
  have hpow : (2:ℕ)^8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
  omega

/-- Splitting `List.ofFn` of a function on `Fin (L+1)` into its head and tail. -/
theorem ofFn_pair_succ {α : Type} {L : Nat} (f : Fin (L + 1) → α) (H : α)
    (g : Nat → α) (h0 : f 0 = H) (hs : ∀ t : Fin L, f t.succ = g (t : Nat)) :
    List.ofFn f = H :: List.ofFn (fun t : Fin L => g (t : Nat)) := by
  rw [List.ofFn_succ]
  have hhead : f 0 = H := h0
  have htail : List.ofFn (fun i : Fin L => f i.succ) = List.ofFn (fun t : Fin L => g (t : Nat)) := by
    refine congrArg List.ofFn (funext fun t => ?_)
    exact hs t
  rw [hhead, htail]

/-- Characterization of `or_array_loop`: after `m = n - i` iterations starting from
index `i` with empty accumulator, the result is the list of pairwise `|||`-fused
elements over the remaining range. -/
theorem loop_char (nums : Slice I64) (n : Usize) (hnlen : n.val ≤ nums.val.length)
    (hn100 : n.val ≤ 100) :
    ∀ (m : Nat) (out : alloc.vec.Vec I64) (i : Usize), i.val ≤ n.val →
      n.val - i.val = m → out.val.length + (n.val - 1 - i.val) ≤ n.val →
      ∃ V : alloc.vec.Vec I64, or_array_loop nums n out i = ok V ∧
        V.val = out.val ++
          (List.ofFn (fun t : Fin (n.val - 1 - i.val) =>
            nums.val[i.val + (t:Nat)]'(by have := t.2; omega) |||
              nums.val[i.val + (t:Nat) + 1]'(by have := t.2; omega))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro out i hi hm hinv
    by_cases hcase : i.val + 1 < n.val
    · -- advancing case
      have hin : i.val < nums.val.length := lt_of_lt_of_le (by omega) hnlen
      have hin1 : i.val + 1 < nums.val.length := lt_of_lt_of_le hcase hnlen
      have hp : (out.val.length + 1) ≤ Usize.max := by
        have h1 : out.val.length + 1 ≤ 101 := by omega
        exact le_trans h1 ten_le_umax
      obtain ⟨w, j, hwval, hjval, hbody⟩ := or_array_loop_body_step nums n out i hcase hin hin1 hp
      have hjn : j.val ≤ n.val := by omega
      have hinv' : w.val.length + (n.val - 1 - j.val) ≤ n.val := by
        rw [hwval]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      obtain ⟨V, hVloop, hVval⟩ := ih (n.val - j.val) (by omega) w j hjn rfl hinv'
      refine ⟨V, ?_, ?_⟩
      · rw [or_array_loop_step, hbody]
        simp only [bind_ok]
        exact hVloop
      · -- value equality for advancing case
        have heq : List.ofFn (fun t : Fin (n.val - 1 - i.val) =>
            nums.val[i.val + (t:Nat)]'(by have := t.2; omega) |||
              nums.val[i.val + (t:Nat) + 1]'(by have := t.2; omega))
            = (nums.val[i.val]'hin ||| nums.val[i.val + 1]'hin1) ::
                List.ofFn (fun t : Fin (n.val - 1 - j.val) =>
                  nums.val[j.val + (t:Nat)]'(by have := t.2; omega) |||
                    nums.val[j.val + (t:Nat) + 1]'(by have := t.2; omega)) := by
          apply List.ext_getElem?
          intro k
          rw [List.getElem?_ofFn]
          by_cases hk0 : k = 0
          · subst hk0
            rw [List.getElem?_cons_zero]
            have hlt : (0 : Nat) < n.val - 1 - i.val := by omega
            rw [dif_pos hlt]
            congr 1
          · -- k ≥ 1
            obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
            rw [List.getElem?_cons_succ]
            have hL : n.val - 1 - i.val = (n.val - 1 - j.val) + 1 := by omega
            by_cases hsk : s < n.val - 1 - j.val
            · -- both in range
              have hk1 : s + 1 < n.val - 1 - i.val := by
                have ha := hL
                have hb := hsk
                omega
              rw [dif_pos hk1, List.getElem?_ofFn, dif_pos hsk]
              have hjv : j.val = i.val + 1 := hjval
              have e1 : i.val + ((⟨s + 1, hk1⟩ : Fin (n.val - 1 - i.val)) : Nat)
                  = j.val + ((⟨s, hsk⟩ : Fin (n.val - 1 - j.val)) : Nat) := by
                simp only [Fin.val_mk]; omega
              have e2 : i.val + ((⟨s + 1, hk1⟩ : Fin (n.val - 1 - i.val)) : Nat) + 1
                  = j.val + ((⟨s, hsk⟩ : Fin (n.val - 1 - j.val)) : Nat) + 1 := by
                simp only [Fin.val_mk]; omega
              congr 1
              congr 1
              · exact getElem_congr_idx (c := nums.val) e1
              · exact getElem_congr_idx (c := nums.val) e2
            · -- both out of range
              have hk1 : ¬ s + 1 < n.val - 1 - i.val := by
                have ha := hL
                have hb := hsk
                omega
              rw [dif_neg hk1, List.getElem?_ofFn, dif_neg hsk]
        rw [hVval, hwval, heq, List.append_assoc, List.cons_append, List.nil_append]
    · -- termination case
      have hzero : n.val - 1 - i.val = 0 := by omega
      refine ⟨out, ?_, ?_⟩
      · rw [or_array_loop_step]
        unfold or_array_loop.body
        have hbit : n.val < 2 ^ (UScalarTy.Usize).numBits := UScalar.hmax n
        have h100 : (101 : ℕ) < 2 ^ (UScalarTy.Usize).numBits := by
          rw [Aeneas.Std.UScalarTy.USize.numBits_eq]
          have h8 := System.Platform.eight_le_numBits
          have hpow : (2:ℕ)^8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h8
          norm_num
          omega
        have hbiti : (i:Nat) + 1 < 2 ^ (UScalarTy.Usize).numBits := by omega
        rw [succ_ok i hbiti, bind_ok]
        rw [if_neg (by show ¬ (i.val + 1 < n.val); exact hcase)]
        simp only [bind_ok]
      · have hnil : List.ofFn (fun t : Fin (n.val - 1 - i.val) =>
            nums.val[i.val + (t:Nat)]'(by have := t.2; omega) |||
              nums.val[i.val + (t:Nat) + 1]'(by have := t.2; omega)) = [] := by
          rw [List.ofFn_eq_nil_iff]
          exact hzero
        rw [hnil, List.append_nil]

end Aegis.OrArray

end -- Aegis.OrArray.Code.Char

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
  sorry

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
  intro r hok _hlen i hi heq
  set n : Usize := Slice.len nums with hn_def
  have hnlen : n.val = nums.val.length := Slice.len_val nums
  have hn100 : n.val ≤ 100 := by rw [hnlen]; exact hmax
  have h2 : 2 ≤ n.val := by rw [hnlen]; exact hmin
  -- `or_array` reduces to the loop on this input.
  have hcond : ¬ (n < 2#usize) := by
    intro h
    have : n.val < 2 := by exact_mod_cast h
    omega
  have harray : or_array nums = or_array_loop nums n (alloc.vec.Vec.new I64) 0#usize := by
    unfold or_array
    rw [← hn_def, if_neg hcond]
  -- the loop result characterisation.
  have hnewlen : (alloc.vec.Vec.new I64).val.length = 0 := rfl
  have hinv : (alloc.vec.Vec.new I64).val.length + (n.val - 1 - (0#usize).val) ≤ n.val := by
    simp only [hnewlen]
    omega
  obtain ⟨V, hVloop, hVval⟩ :=
    loop_char nums n (le_of_eq hnlen) hn100 n.val (alloc.vec.Vec.new I64) 0#usize
      (by simp) (by simp) hinv
  -- the loop on this input returns `r`, hence `r = V`.
  have hrV : r.val = V.val := by
    have hrv : or_array_loop nums n (alloc.vec.Vec.new I64) 0#usize = ok r := harray ▸ hok
    rw [hVloop] at hrv
    have hrVeq : r = V := by simpa using hrv.symm
    exact congrArg alloc.vec.Vec.val hrVeq
  have hidx : i < n.val - 1 := by rw [hnlen]; exact hi
  have hlenV : V.val.length = n.val - 1 := by
    have h0 : (0#usize).val = 0 := rfl
    rw [hVval, List.length_append, List.length_ofFn, hnewlen, h0]
    simp only [Nat.zero_add]
    omega
  have hmem : i < V.val.length := by omega
  -- compute the i-th element of the ofFn list.
  have hval : V.val = List.ofFn (fun t : Fin (n.val - 1 - (0:Nat)) =>
      nums.val[(0:Nat) + (t:Nat)]'(by have := t.2; omega) |||
        nums.val[(0:Nat) + (t:Nat) + 1]'(by have := t.2; omega)) := by
    have hnil : (alloc.vec.Vec.new I64).val = [] := rfl
    rw [hVval, hnil, List.nil_append]
    rfl
  have hget : V.val[i]'hmem =
      nums.val[i]'(by have := hnlen; omega) |||
        nums.val[i + 1]'(by have := hnlen; omega) := by
    have hlt : i < n.val - 1 - (0:Nat) := by simpa using hidx
    -- compare getElem? on both sides.
    have hlhs : V.val[i]? = some (V.val[i]'hmem) := List.getElem?_eq_getElem hmem
    have hrhs : V.val[i]? =
        some (nums.val[i]'(by have := hnlen; omega) |||
          nums.val[i + 1]'(by have := hnlen; omega)) := by
      conv_lhs => rw [hval]
      rw [List.getElem?_ofFn]
      rw [dif_pos hlt]
      simp only [Fin.val_mk, Nat.zero_add]
    have heqsome : some (V.val[i]'hmem) =
        some (nums.val[i]'(by have := hnlen; omega) |||
          nums.val[i + 1]'(by have := hnlen; omega)) := by
      rw [← hlhs, hrhs]
    exact (Option.some.injEq _ _ ▸ heqsome)
  -- finish: OR of equal values is that value.
  show (r.val[i]).val = (nums.val[i]).val
  have hri : (r.val[i]).val = (V.val[i]'hmem).val := by
    have hge : r.val[i]'(by omega) = V.val[i]'hmem := getElem_congr_coll hrV
    exact congrArg (fun x => x.val) hge
  rw [hri, hget]
  have hI64 : nums.val[i + 1]'(by have := hnlen; omega) = nums.val[i]'(by have := hnlen; omega) :=
    IScalar.val_eq_imp _ _ heq.symm
  rw [hI64]
  have hself : (nums.val[i]'(by have := hnlen; omega)) |||
      (nums.val[i]'(by have := hnlen; omega)) = nums.val[i]'(by have := hnlen; omega) := by
    ext b <;> simp
  rw [hself]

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
