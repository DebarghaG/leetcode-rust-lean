import Aegis.Search.Code.Funs

/-
Proof of `spec_5` (binary-search).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Search.Correctness

/-!
# Correctness of `Aegis.Search.search`
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.Search

/-- `lift` on a `Result` just wraps the value in `ok`. -/
theorem lift_eq {α : Type} (x : Result α) : lift x = ok x := rfl

/-- The literal `1#usize` has value `1`. -/
theorem one_uscalar_val : (1#usize : Usize).val = 1 := rfl

/-- One unfolding step of the `loop` combinator. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
          | cont y => Aeneas.Std.loop body y
          | done y => ok y) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Unfolding equation for `search_loop`: one iteration of the binary search. -/
theorem search_loop_iter (nums : Slice Std.I64) (target : Std.I64) (lo hi : Usize) :
    search_loop nums target lo hi =
      (do let r ← search_loop.body nums target lo hi
          match r with
          | cont y => search_loop nums target y.1 y.2
          | done y => ok y) := by
  conv_lhs => rw [search_loop]
  conv_lhs => rw [loop_step]
  dsimp only
  congr 1
  funext y
  cases y with
  | cont a => rfl
  | done a => rfl

/-- Value of truncated subtraction on `Usize` when `lo ≤ hi`. -/
theorem UScalar.sub_eq (hi lo : Usize) (h : lo ≤ hi) :
    hi - lo = ok ⟨hi.val - lo.val, by have := UScalar.hmax hi; omega⟩ := by
  show Aeneas.Std.UScalar.sub hi lo = _
  unfold Aeneas.Std.UScalar.sub
  rw [if_neg (by simpa using h)]
  congr 1
  rw [UScalar.mk.injEq]
  exact (BitVec.ofFin_eq_ofNat (x := (⟨hi.val - lo.val, by have := UScalar.hmax hi; omega⟩ :
    Fin (2 ^ UScalarTy.Usize.numBits)))).symm

/-- Value of addition on `Usize` when the sum is bounded. -/
theorem UScalar.add_eq (x y : Usize) (h : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    x + y = ok ⟨x.val + y.val, h⟩ := by
  show Aeneas.Std.UScalar.add x y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  have hb : decide (x.val + y.val < 2 ^ UScalarTy.Usize.numBits) = true := by
    rw [decide_eq_true_eq]; exact h
  simp only [hb, dif_pos]
  rfl

/-- Value of division on `Usize` by `2`. -/
theorem UScalar.div_two_eq (x : Usize) :
    x / 2#usize = ok ⟨x.val / 2, by have := UScalar.hmax x; omega⟩ := by
  show Aeneas.Std.UScalar.div x (2#usize) = _
  unfold Aeneas.Std.UScalar.div
  rw [if_pos (by decide)]
  congr 1

/-- Value of `UScalar.hcast .I64 mid` as an integer, when `mid` fits in 63 bits. -/
theorem hcast_val (mid : Usize) (h : mid.val < 2 ^ 63) :
    (UScalar.hcast .I64 mid).val = (mid.val : ℤ) := by
  unfold Aeneas.Std.UScalar.hcast Aeneas.Std.IScalar.val
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toInt_setWidth]
  have he : mid.bv.toNat = mid.val := rfl
  have hlt : (mid.bv.toNat : ℤ) < (2 ^ 64 : Nat) := by
    have hh : (mid.val : ℤ) < 2 ^ 63 := by exact_mod_cast h
    omega
  have hpos : (0 : ℤ) ≤ (mid.bv.toNat : ℤ) := by positivity
  have hmod : (mid.bv.toNat : ℤ) % ((2 ^ 64 : Nat) : ℤ) = (mid.bv.toNat : ℤ) :=
    Int.emod_eq_of_lt hpos hlt
  have hhalf : (mid.bv.toNat : ℤ) % ((2 ^ 64 : Nat) : ℤ)
      < (((2 ^ 64 : Nat) : ℤ) + 1) / 2 := by rw [hmod]; push_cast; omega
  have hnum : IScalarTy.I64.numBits = 64 := rfl
  rw [hnum, Int.bmod_eq_emod_of_lt hhalf, hmod]
  rfl

/-- Unfolding of `search_loop.body` when `lo < hi`. -/
theorem search_loop_body_active (nums : Slice Std.I64) (target : Std.I64) (lo hi : Usize)
    (hlt : lo < hi) :
    search_loop.body nums target lo hi =
      (do let i ← hi - lo
          let i1 ← i / 2#usize
          let mid ← lo + i1
          let i2 ← Slice.index_usize nums mid
          if i2 = target
          then let i3 ← lift (UScalar.hcast .I64 mid)
               ok (done i3)
          else if i2 < target
          then let lo1 ← mid + 1#usize
               ok (cont (lo1, hi))
          else ok (cont (lo, mid))) := by
  unfold Aegis.Search.search_loop.body
  rw [if_pos hlt]

/-- Local strict sortedness implies monotonicity of values on valid indices. -/
theorem sorted_mono (nums : Slice Std.I64)
    (hsorted : ∀ (i : ℕ) (h : i + 1 < nums.val.length),
        (nums.val.get ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩).val
          < (nums.val.get ⟨i + 1, h⟩).val) :
    ∀ (i j : ℕ) (hi : i < nums.val.length) (hj : j < nums.val.length),
      i ≤ j → (nums.val.get ⟨i, hi⟩).val ≤ (nums.val.get ⟨j, hj⟩).val := by
  intro i j hi hj hle
  -- induct on the gap j - i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    -- j = i + (d + 1); use sortedness at index i + d, then ih on i and i+d
    have hid : i + d < nums.val.length := by omega
    have hstep := hsorted (i + d) (by omega)
    have hle1 : (nums.val.get ⟨i, hi⟩).val ≤ (nums.val.get ⟨i + d, hid⟩).val :=
      ih i hi hid
    have hkey : (nums.val.get ⟨i + d, hid⟩).val
        ≤ (nums.val.get ⟨i + d + 1, hj⟩).val := le_of_lt hstep
    exact le_trans hle1 hkey

/-- In a sorted (strictly ascending) `nums`, if target occurs at index `k` with
`lo ≤ k < hi`, then the binary-search loop over `[lo, hi)` does not return `-1`. -/
theorem search_loop_not_neg_one
    (nums : Slice Std.I64) (target : Std.I64)
    (hsorted : ∀ (i : ℕ) (h : i + 1 < nums.val.length),
        (nums.val.get ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩).val
          < (nums.val.get ⟨i + 1, h⟩).val)
    (hn : nums.val.length < 2 ^ 63) :
    ∀ (N : ℕ) (lo hi : Usize) (r : Std.I64),
      hi.val - lo.val ≤ N → hi.val ≤ nums.val.length →
      search_loop nums target lo hi = ok r →
      (∃ (k : ℕ) (hk : k < nums.val.length),
        lo.val ≤ k ∧ k < hi.val ∧ (nums.val.get ⟨k, hk⟩).val = target.val) →
      r.val ≠ -1 := by
  intro N
  induction N with
  | zero =>
    intro lo hi r hmeas hlen hloop hk
    -- hi.val - lo.val ≤ 0, so lo ≥ hi; but lo ≤ k < hi gives contradiction
    obtain ⟨k, hk, hlo, hhi, _⟩ := hk
    omega
  | succ N ih =>
    intro lo hi r hmeas hlen hloop hk
    obtain ⟨k, hk, hlo, hhi, htarget⟩ := hk
    by_cases hlt : lo < hi
    · -- active range: compute the body step
      -- bounds on lo, hi
      have hlo_le_hi : lo ≤ hi := le_of_lt hlt
      have hmax := UScalar.hmax hi
      -- the value of mid as a Usize
      set mid : Usize := ⟨lo.val + (hi.val - lo.val) / 2, by omega⟩ with hmid_def
      have hmid_val : mid.val = lo.val + (hi.val - lo.val) / 2 := rfl
      -- mid < hi
      have hmid_lt_hi : mid.val < hi.val := by rw [hmid_val]; omega
      -- lo ≤ mid
      have hlo_le_mid : lo.val ≤ mid.val := by rw [hmid_val]; omega
      -- mid is a valid index into nums
      have hmid_len : mid.val < nums.val.length := lt_of_lt_of_le hmid_lt_hi hlen
      -- unfold the loop body
      rw [search_loop_iter, search_loop_body_active nums target lo hi hlt] at hloop
      -- value of hi - lo (a Result-valued subtraction)
      have subv : (hi - lo : Result (UScalar UScalarTy.Usize))
          = ok ⟨hi.val - lo.val, by omega⟩ := UScalar.sub_eq hi lo hlo_le_hi
      -- value of index_usize
      have idxv : Slice.index_usize nums mid
          = (ok (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64) : Result Std.I64) := by
        unfold Aeneas.Std.Slice.index_usize
        have hs : nums[mid.val]? = some (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64) :=
          (List.getElem_eq_iff hmid_len).mp rfl
        rw [show nums[mid]? = nums[mid.val]? from rfl, hs]
      rw [subv] at hloop
      simp only [bind_ok] at hloop
      -- reduce the division bind
      have hdivv : (⟨hi.val - lo.val, by omega⟩ : Usize) / 2#usize
          = ok ⟨(hi.val - lo.val) / 2, by omega⟩ := UScalar.div_two_eq _
      rw [hdivv] at hloop
      simp only [bind_ok] at hloop
      -- reduce the addition bind to reach `mid`
      have hbound : lo.val + ((hi.val - lo.val) / 2) < 2 ^ UScalarTy.Usize.numBits := by
        have := UScalar.hmax lo; omega
      have haddv : (lo + (⟨(hi.val - lo.val) / 2, by omega⟩ : Usize)
          : Result (UScalar UScalarTy.Usize))
          = ok mid := by
        have := UScalar.add_eq lo ⟨(hi.val - lo.val) / 2, by omega⟩ hbound
        rw [this]
        apply congrArg
        rfl
      rw [haddv] at hloop
      simp only [bind_ok] at hloop
      rw [idxv] at hloop
      simp only [bind_ok] at hloop
      set elem : Std.I64 := nums.val.get ⟨mid.val, hmid_len⟩ with hedef
      by_cases heq : elem = target
      · -- found case: r.val = mid.val ≥ 0, so ≠ -1
        rw [if_pos heq] at hloop
        simp only [Aeneas.Std.lift, bind_ok] at hloop
        have hval : mid.val < 2 ^ 63 := by
          have : mid.val < hi.val := hmid_lt_hi
          omega
        -- reduce hloop to an equation between two `ok`s
        have heq2 : (ok (UScalar.hcast .I64 mid) : Result Std.I64) = ok r := by
          rw [← hloop]
        rw [Result.ok.injEq] at heq2
        -- heq2 : UScalar.hcast .I64 mid = r
        have : r.val = (mid.val : ℤ) := by
          rw [← heq2, hcast_val mid hval]
        omega
      · by_cases hlt2 : elem < target
        · -- recurse upward on (mid+1, hi)
          rw [if_neg heq, if_pos hlt2] at hloop
          -- reduce the `mid + 1` bind
          have hbound : mid.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits := by
            have := UScalar.hmax mid; rw [one_uscalar_val]; omega
          have hadd1 : (mid + (1#usize) : Result (UScalar UScalarTy.Usize))
              = ok ⟨mid.val + 1, by have := UScalar.hmax mid; omega⟩ := by
            have := UScalar.add_eq mid (1#usize) hbound
            rw [this]; apply congrArg; rfl
          rw [hadd1] at hloop
          simp only [bind_ok] at hloop
          -- the new lower bound for the recursive call
          set mid1 : Usize := ⟨mid.val + 1, by have := UScalar.hmax mid; omega⟩ with hmid1_def
          have hmid1_val : mid1.val = mid.val + 1 := rfl
          -- now hloop : search_loop nums target mid1 hi = ok r
          -- find new witness: target occurs at index k with mid < k
          have hmid_lt_k : mid.val < k := by
            -- nums[mid] = elem < target = nums[k], so by monotonicity mid < k
            by_contra hcon
            push_neg at hcon
            have hmono := sorted_mono nums hsorted k mid.val hk hmid_len hcon
            -- hmono : val_k ≤ val_mid = elem, but val_k = target > elem
            rw [htarget] at hmono
            -- hmono : target.val ≤ (nums.get mid).val ; hlt2 : elem.val < target.val
            have hlt2' : (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64).val < target.val := hlt2
            omega
          refine ih mid1 hi r ?_ ?_ ?_ ⟨k, hk, by omega, hhi, htarget⟩
          · -- measure: hi.val - mid1.val ≤ N
            show hi.val - mid1.val ≤ N
            have h1 : mid1.val = mid.val + 1 := hmid1_val
            have h2 : lo.val ≤ mid.val := hlo_le_mid
            have h3 : hi.val - lo.val ≤ N + 1 := hmeas
            omega
          · show hi.val ≤ nums.val.length
            exact hlen
          · exact hloop
        · -- recurse downward on (lo, mid)
          rw [if_neg heq, if_neg hlt2] at hloop
          simp only [bind_ok] at hloop
          -- now hloop : search_loop nums target lo mid = ok r
          -- target occurs at index k with lo ≤ k < mid
          have hkt_mid : k < mid.val := by
            -- nums[mid] = elem ≥ target = nums[k]; strict sort ⇒ k < mid
            by_contra hcon
            push_neg at hcon
            have hmono := sorted_mono nums hsorted mid.val k hmid_len hk hcon
            -- hmono : val_mid ≤ val_k, i.e. elem ≤ target
            rw [htarget] at hmono
            -- elem ≠ target and elem ≤ target ⇒ elem < target, contradiction with hlt2
            have hne : elem ≠ target := heq
            have hlt_target : elem < target := lt_of_le_of_ne hmono hne
            exact absurd hlt_target hlt2
          refine ih lo mid r ?_ ?_ ?_ ⟨k, hk, hlo, by omega, htarget⟩
          · have := UScalar.hmax hi; omega
          · omega
          · exact hloop
    · -- empty range: contradiction with lo ≤ k < hi
      exfalso
      have : hi.val ≤ lo.val := Nat.not_lt.mp hlt
      omega

/-- When the range is empty, the loop body returns the sentinel value `-1`. -/
theorem search_loop_body_empty_val (nums : Slice Std.I64) (target : Std.I64)
    (lo hi : Usize) (h : ¬ lo < hi) :
    ∃ V : Std.I64, search_loop.body nums target lo hi
      = (ok (done V) : Result (ControlFlow (Usize × Usize) Std.I64)) ∧ V.val = -1 := by
  unfold search_loop.body
  rw [if_neg h]
  exact ⟨_, rfl, rfl⟩

/-- The binary-search loop over `[lo, hi)` returns either `-1`, or a valid nat index
`i` with `lo ≤ i < hi` into `nums` whose value equals `target`. -/
theorem search_loop_eq_neg_one_or_found
    (nums : Slice Std.I64) (target : Std.I64)
    (hn : nums.val.length < 2 ^ 63) :
    ∀ (N : ℕ) (lo hi : Usize) (r : Std.I64),
      hi.val - lo.val ≤ N → hi.val ≤ nums.val.length →
      search_loop nums target lo hi = ok r →
      (r.val = -1 ∨
        (∃ (i : ℕ) (hi2 : i < nums.val.length),
          lo.val ≤ (i : ℤ) ∧ (i : ℤ) < hi.val ∧
            (nums.val.get ⟨i, hi2⟩).val = target.val)) := by
  intro N
  induction N with
  | zero =>
    intro lo hi r hmeas hlen hloop
    -- hi.val - lo.val ≤ 0 ⇒ hi ≤ lo ⇒ empty range ⇒ loop returns -1
    have hnot : ¬ lo < hi := by
      intro hlt0
      have : lo.val < hi.val := hlt0
      omega
    have hle : hi ≤ lo := not_lt.mp hnot
    
    -- unfold one iteration; the body returns done (sentinel) when ¬ lo < hi
    have hnot : ¬ lo < hi := not_lt.mpr hle
    rw [search_loop_iter] at hloop
    -- the body reduces to `ok (done V)` for some V with V.val = -1
    obtain ⟨V, hV, hval⟩ := search_loop_body_empty_val nums target lo hi hnot
    rw [hV] at hloop
    simp only [bind_ok] at hloop
    -- hloop : ok V = ok r
    have hr : r = V := (Result.ok.injEq ..).mp hloop.symm
    exact Or.inl (by rw [hr]; exact hval)
  | succ N ih =>
    intro lo hi r hmeas hlen hloop
    by_cases hlt : lo < hi
    · -- active range
      have hlo_le_hi : lo ≤ hi := le_of_lt hlt
      have hlo_lt_hi : lo.val < hi.val := hlt
      have hmax := UScalar.hmax hi
      set mid : Usize := ⟨lo.val + (hi.val - lo.val) / 2, by omega⟩ with hmid_def
      have hmid_val : mid.val = lo.val + (hi.val - lo.val) / 2 := rfl
      have hmid_lt_hi : mid.val < hi.val := by rw [hmid_val]; omega
      have hlo_le_mid : lo.val ≤ mid.val := by rw [hmid_val]; omega
      have hmid_len : mid.val < nums.val.length := lt_of_lt_of_le hmid_lt_hi hlen
      rw [search_loop_iter, search_loop_body_active nums target lo hi hlt] at hloop
      have subv : (hi - lo : Result (UScalar UScalarTy.Usize))
          = ok ⟨hi.val - lo.val, by omega⟩ := UScalar.sub_eq hi lo hlo_le_hi
      have idxv : Slice.index_usize nums mid
          = (ok (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64) : Result Std.I64) := by
        unfold Aeneas.Std.Slice.index_usize
        have hs : nums[mid.val]? = some (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64) :=
          (List.getElem_eq_iff hmid_len).mp rfl
        rw [show nums[mid]? = nums[mid.val]? from rfl, hs]
      rw [subv] at hloop
      simp only [bind_ok] at hloop
      have hdivv : (⟨hi.val - lo.val, by omega⟩ : Usize) / 2#usize
          = ok ⟨(hi.val - lo.val) / 2, by omega⟩ := UScalar.div_two_eq _
      rw [hdivv] at hloop
      simp only [bind_ok] at hloop
      have hbound : lo.val + ((hi.val - lo.val) / 2) < 2 ^ UScalarTy.Usize.numBits := by
        have := UScalar.hmax lo; omega
      have haddv : (lo + (⟨(hi.val - lo.val) / 2, by omega⟩ : Usize)
          : Result (UScalar UScalarTy.Usize))
          = ok mid := by
        have := UScalar.add_eq lo ⟨(hi.val - lo.val) / 2, by omega⟩ hbound
        rw [this]; apply congrArg; rfl
      rw [haddv] at hloop
      simp only [bind_ok] at hloop
      rw [idxv] at hloop
      simp only [bind_ok] at hloop
      set elem : Std.I64 := nums.val.get ⟨mid.val, hmid_len⟩ with hedef
      by_cases heq : elem = target
      · -- found: r = hcast mid, value = mid.val = target
        rw [if_pos heq] at hloop
        simp only [Aeneas.Std.lift, bind_ok] at hloop
        have hval : mid.val < 2 ^ 63 := by
          have : mid.val < hi.val := hmid_lt_hi
          omega
        have heq2 : (ok (UScalar.hcast .I64 mid) : Result Std.I64) = ok r := by
          rw [← hloop]
        rw [Result.ok.injEq] at heq2
        have hrv : r.val = mid.val := by
          have := congrArg (fun x : Std.I64 => x.val) heq2
          rw [hcast_val mid hval] at this
          exact_mod_cast this.symm
        refine Or.inr ⟨mid.val, hmid_len, by omega, by omega, ?_⟩
        -- value at mid.val is elem = target
        show (nums.val.get ⟨mid.val, hmid_len⟩ : Std.I64).val = target.val
        rw [← hedef, heq]
      · by_cases hlt2 : elem < target
        · -- recurse upward on (mid+1, hi)
          rw [if_neg heq, if_pos hlt2] at hloop
          have hbound : mid.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits := by
            have := UScalar.hmax mid; rw [one_uscalar_val]; omega
          have hadd1 : (mid + (1#usize) : Result (UScalar UScalarTy.Usize))
              = ok ⟨mid.val + 1, by have := UScalar.hmax mid; omega⟩ := by
            have := UScalar.add_eq mid (1#usize) hbound
            rw [this]; apply congrArg; rfl
          rw [hadd1] at hloop
          simp only [bind_ok] at hloop
          set mid1 : Usize := ⟨mid.val + 1, by have := UScalar.hmax mid; omega⟩ with hmid1_def
          have hmid1_val : mid1.val = mid.val + 1 := rfl
          -- hloop : search_loop nums target mid1 hi = ok r
          rcases ih mid1 hi r (show hi.val - mid1.val ≤ N by omega) hlen hloop with h | h
          · exact Or.inl h
          · obtain ⟨i, hi2, hlo, hhi, hval⟩ := h
            exact Or.inr ⟨i, hi2, by omega, hhi, hval⟩
        · -- recurse downward on (lo, mid)
          rw [if_neg heq, if_neg hlt2] at hloop
          simp only [bind_ok] at hloop
          rcases ih lo mid r (show mid.val - lo.val ≤ N by omega)
              (show mid.val ≤ nums.val.length by omega) hloop with h | h
          · exact Or.inl h
          · obtain ⟨i, hi2, hlo, hhi, hval⟩ := h
            exact Or.inr ⟨i, hi2, hlo, by omega, hval⟩
    · -- empty range: loop returns -1
      rw [search_loop_iter] at hloop
      obtain ⟨V, hV, hval⟩ := search_loop_body_empty_val nums target lo hi hlt
      rw [hV] at hloop
      simp only [bind_ok] at hloop
      have hr : r = V := (Result.ok.injEq ..).mp hloop.symm
      exact Or.inl (by rw [hr]; exact hval)

end Aegis.Search

end -- Aegis.Search.Correctness

/-!
# Specifications of `Aegis.Search.search`

LeetCode problem `binary-search`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Search

def entry (nums : Slice Std.I64) (i : ℕ) (h : i < nums.val.length) : ℤ :=
  (nums.val.get ⟨i, h⟩).val

def SortedStrict (nums : Slice Std.I64) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < nums.val.length),
    entry nums i (Nat.lt_trans (Nat.lt_succ_self i) h) < entry nums (i + 1) h

def Occurs (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  ∃ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val

def Pre (nums : Slice Std.I64) (target : Std.I64) : Prop :=
  1 ≤ nums.val.length ∧
  nums.val.length ≤ 10000 ∧
  SortedStrict nums ∧
  (∀ (i : ℕ) (h : i < nums.val.length),
      -10000 ≤ entry nums i h ∧ entry nums i h ≤ 10000) ∧
  -10000 ≤ target.val ∧
  target.val ≤ 10000

/-- The function returns a result r and the following holds. If there exists an index i with 0 <= i < len(nums) and nums[i] = target, then 0 <= r < len(nums) and nums[r] = target. If no such index exists, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_1 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r ∧
      (Occurs nums target →
        0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
          (∀ (h : r.val.toNat < nums.val.length),
            entry nums r.val.toNat h = target.val)) ∧
      (¬ Occurs nums target → r.val = -1)) := by
  sorry

/-- The function returns a result r; it does not fail with overflow, out-of-bounds access, or panic.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_2 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∃ r, Aegis.Search.search nums target = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∃ r, Aegis.Search.search nums target = ok r) := by
  sorry

/-- Whenever the function returns a result r, either r = -1 or 0 <= r < len(nums).
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_3 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ)) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      r.val = -1 ∨ (0 ≤ r.val ∧ r.val < (nums.val.length : ℤ))) := by
  sorry

/-- Whenever the function returns a result r and r != -1, then 0 <= r < len(nums) and nums[r] = target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_4 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val ≠ -1 →
      0 ≤ r.val ∧ r.val < (nums.val.length : ℤ) ∧
        (∀ (h : r.val.toNat < nums.val.length),
          entry nums r.val.toNat h = target.val)) := by
  sorry

/-- Whenever the function returns a result r and target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target, then r = -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_5 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1 := by
  obtain ⟨hlen1, hlen2, hsorted, _hrange, _ht1, _ht2⟩ := hpre
  intro r hr hnf
  have hprobe1 : (0#usize : Std.Usize).val = 0 := rfl
  have hprobe2 : (Slice.len nums).val = nums.val.length := rfl
  have hn : nums.val.length < 2 ^ 63 := by omega
  have hloop : Aegis.Search.search_loop nums target 0#usize (Slice.len nums) = ok r := hr
  have := Aegis.Search.search_loop_eq_neg_one_or_found nums target hn
    (nums.val.length) 0#usize (Slice.len nums) r
    (by simp [hprobe1, hprobe2]) (by rw [hprobe2]) hloop
  rcases this with h | h
  · exact h
  · obtain ⟨i, hi2, hlo, hhi, hval⟩ := h
    have hne := hnf i hi2
    simp only [entry] at hne
    exact absurd hval hne

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      (∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) →
      r.val = -1) := by
  sorry

/-- Whenever the function returns a result r and r = -1, then target does not occur in nums, i.e. for every i with 0 <= i < len(nums), nums[i] != target.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_6 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → r.val = -1 →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h ≠ target.val) := by
  sorry

/-- Whenever the function returns a result r, target occurs in nums (there exists i with 0 <= i < len(nums) and nums[i] = target) if and only if r != -1.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_7 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → (Occurs nums target ↔ r.val ≠ -1)) := by
  sorry

/-- Whenever the function returns a result r and target occurs in nums, then for every i with 0 <= i < len(nums), if nums[i] = target then r = i.
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_8 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r → Occurs nums target →
      ∀ (i : ℕ) (h : i < nums.val.length), entry nums i h = target.val → r.val = (i : ℤ)) := by
  sorry

/-- Whenever the function returns a result r with 0 <= r < len(nums), then for every i with 0 <= i < r, nums[i] < target, and for every i with r < i < len(nums), target < nums[i].
  Preconditions: 1 <= len(nums) <= 10000; nums is sorted in strictly ascending order, i.e. for every i with 0 <= i < len(nums)-1, nums[i] < nums[i+1] (so all entries are distinct); and every entry nums[i] and target satisfy -10000 <= nums[i] <= 10000 and -10000 <= target <= 10000. -/
theorem spec_9 (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target) :
    ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64) (target : Std.I64) (hpre : Pre nums target), ∀ r, Aegis.Search.search nums target = ok r →
      0 ≤ r.val → r.val < (nums.val.length : ℤ) →
      (∀ (i : ℕ) (hir : i < r.val.toNat) (h : i < nums.val.length),
        entry nums i h < target.val) ∧
      (∀ (i : ℕ) (hri : r.val.toNat < i) (h : i < nums.val.length),
        target.val < entry nums i h)) := by
  sorry

end AegisSpec.Search
