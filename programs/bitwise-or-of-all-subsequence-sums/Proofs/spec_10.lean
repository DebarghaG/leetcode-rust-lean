import Aegis.SubsequenceSumOr.Code.Funs

/-
Proof of `spec_10` (bitwise-or-of-all-subsequence-sums).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.SubsequenceSumOr.Div

/-!
# Divisibility invariant for `subsequence_sum_or`

If every element of `nums` is divisible by `2^k`, then the result of
`subsequence_sum_or` is divisible by `2^k`.
-/

open Aeneas Aeneas.Std Result
open Aegis.SubsequenceSumOr

namespace Aegis.SubsequenceSumOr.Div

/-- If `d ∣ m` and `d ∣ x`, then `d ∣ bmod x m`. -/
theorem dvd_bmod_of_dvd {d : ℤ} {x : ℤ} {m : ℕ} (hm : d ∣ (m : ℤ)) (hx : d ∣ x) :
    d ∣ Int.bmod x m := by
  have key : Int.bmod x m = x - m * Int.bdiv x m := Int.bmod_eq_self_sub_mul_bdiv x m
  have hdvd : d ∣ (m : ℤ) * Int.bdiv x m := Dvd.dvd.mul_right hm _
  rw [key]
  exact dvd_sub hx hdvd

/-- If `d ∣ m` and `d ∣ bmod x m`, then `d ∣ x`. -/
theorem dvd_of_dvd_bmod {d : ℤ} {x : ℤ} {m : ℕ} (hm : d ∣ (m : ℤ)) (hb : d ∣ Int.bmod x m) :
    d ∣ x := by
  have key : Int.bmod x m = x - m * Int.bdiv x m := Int.bmod_eq_self_sub_mul_bdiv x m
  have hdvd : d ∣ (m : ℤ) * Int.bdiv x m := Dvd.dvd.mul_right hm _
  have hx : x = Int.bmod x m + m * Int.bdiv x m := by rw [key]; ring
  rw [hx]
  exact dvd_add hb hdvd

/-- Bitwise OR preserves divisibility by `2^k` on `Std.I64`. -/
theorem dvd_or {a b : Std.I64} {k : ℕ} (hk : k ≤ 64)
    (ha : (2 : ℤ) ^ k ∣ a.val) (hb : (2 : ℤ) ^ k ∣ b.val) :
    (2 : ℤ) ^ k ∣ (a ||| b).val := by
  -- `(a ||| b).val = (a.bv ||| b.bv).toInt`
  have hval : (a ||| b).val = ((a.bv ||| b.bv).toInt) := rfl
  rw [hval, BitVec.toInt_or]
  set N : ℕ := a.bv.toNat ||| b.bv.toNat with hN
  -- the modulus is `(2:ℤ)^64 = ((2^64 : ℕ) : ℤ)`
  have hmodcast : ((2 : ℤ) ^ 64) = (((2 ^ 64 : ℕ)) : ℤ) := by push_cast
  have hpow : ((2 : ℤ) ^ k) ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    rw [← hmodcast]; exact pow_dvd_pow _ hk
  -- `a.val = bmod a.bv.toNat (2^64)` definitionally
  have hav : a.val = Int.bmod a.bv.toNat (2 ^ 64 : ℕ) := by
    show a.bv.toInt = _; exact BitVec.toInt_eq_toNat_bmod a.bv
  have hbv : b.val = Int.bmod b.bv.toNat (2 ^ 64 : ℕ) := by
    show b.bv.toInt = _; exact BitVec.toInt_eq_toNat_bmod b.bv
  -- `2^k ∣ a.bv.toNat` and `2^k ∣ b.bv.toNat`
  have h1 : (2 : ℤ) ^ k ∣ a.bv.toNat := by
    rw [hav] at ha
    exact dvd_of_dvd_bmod hpow ha
  have h2 : (2 : ℤ) ^ k ∣ b.bv.toNat := by
    rw [hbv] at hb
    exact dvd_of_dvd_bmod hpow hb
  -- `2^k ∣ N`
  have hNint : ((2 : ℤ) ^ k) ∣ (N : ℤ) := by
    have hnatdvd1 : (2 ^ k : ℕ) ∣ a.bv.toNat := by exact_mod_cast h1
    have hnatdvd2 : (2 ^ k : ℕ) ∣ b.bv.toNat := by exact_mod_cast h2
    have hm1 : a.bv.toNat % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd hnatdvd1
    have hm2 : b.bv.toNat % 2 ^ k = 0 := Nat.mod_eq_zero_of_dvd hnatdvd2
    have hnatN : (2 ^ k : ℕ) ∣ N := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hN, Nat.or_mod_two_pow, hm1, hm2]
      rfl
    exact_mod_cast hnatN
  exact dvd_bmod_of_dvd hpow hNint

theorem numBits_I64 : Aeneas.Std.I64.numBits = 64 := by
  simp [Aeneas.Std.I64.numBits]

theorem numBits_I64' : Aeneas.Std.IScalarTy.I64.numBits = 64 := by
  simp [Aeneas.Std.I64.numBits]

/-- Value of `ofIntCore` equals the nonnegative integer when in range. -/
theorem ofIntCore_val (x : ℤ) (hxlo : 0 ≤ x)
    (hbound : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    (IScalar.ofIntCore x hbound).val = x := by
  have hhi := hbound.2
  have hnum : Aeneas.Std.IScalarTy.I64.numBits = 64 := numBits_I64'
  show (IScalar.ofIntCore x hbound).bv.toInt = x
  unfold IScalar.ofIntCore
  simp only []
  -- name the width and the value
  set n : ℕ := Aeneas.Std.IScalarTy.I64.numBits with hn
  set x' : ℕ := (x % 2 ^ n).toNat with hx'
  have hn1 : 1 ≤ n := by rw [hnum]; norm_num
  have heq : (2:ℤ) ^ (n - 1) * 2 = 2 ^ n := by
    have h2 : (2:ℤ) ^ n = 2 ^ ((n - 1) + 1) := by rw [show (n - 1) + 1 = n from by omega]
    rw [h2, pow_succ]
  have hxhi' : x < 2 ^ n := by nlinarith [hhi, heq]
  have hmod : x % 2 ^ n = x := Int.emod_eq_of_lt hxlo hxhi'
  have hx'val : x' = x.toNat := by rw [hx', hmod]
  have hx'lt : x' < 2 ^ (n - 1) := by
    rw [hx'val]
    have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hxlo
    have h2 : (x.toNat : ℤ) < ((2 ^ (n - 1) : ℕ) : ℤ) := by rw [h1]; exact_mod_cast hhi
    exact_mod_cast h2
  have hx1 : x' < 2 ^ n := lt_of_lt_of_le hx'lt (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the bitvector value, abstracted as `b`
  have hbtoNat : ({ toFin := ⟨x', hx1⟩ } : BitVec n).toNat = x' := BitVec.toNat_ofFin _
  have hlt : 2 * ({ toFin := ⟨x', hx1⟩ } : BitVec n).toNat < 2 ^ n := by
    rw [hbtoNat]
    have hpow : (2:ℕ) * 2 ^ (n - 1) = 2 ^ n := by
      have hn1' : (2:ℕ) ^ n = 2 ^ ((n - 1) + 1) := by rw [show (n - 1) + 1 = n from by omega]
      rw [hn1', pow_succ']
    omega
  have hgoal : ({ toFin := ⟨x', hx1⟩ } : BitVec n).toInt = x := by
    rw [BitVec.toInt_eq_toNat_of_lt hlt, hbtoNat, hx'val, Int.toNat_of_nonneg hxlo]
  exact hgoal

/-- The monad addition returns an ok value equal to the sum when in range. -/
theorem add_eq_ok (a b : Std.I64)
    (hnn : 0 ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 63) :
    ∃ w : Std.I64, (a + b) = ok w ∧ w.val = a.val + b.val := by
  have hrange : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) := by
    rw [numBits_I64']
    refine ⟨?_, ?_⟩
    · have : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
      rw [this]; nlinarith [hnn, hhi]
    · have : (2:ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
      rw [this]; exact hhi
  have hbnd : IScalar.check_bounds Aeneas.Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hrange
  refine ⟨IScalar.ofIntCore (a.val + b.val) hrange, ?_, ?_⟩
  · show IScalar.add a b = ok _
    unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
    rw [dif_pos hbnd]
    rfl
  · exact ofIntCore_val _ hnn hrange

theorem loop_step (nums : Slice Std.I64) (ans sum : Std.I64) (n i : Std.Usize)
    (x : Std.I64) {s : Std.I64} {j : Std.Usize}
    (h : (i : ℕ) < (n : ℕ))
    (hx : Slice.index_usize nums i = ok x)
    (hs : sum + x = ok s) (hi : i + 1#usize = ok j) :
    subsequence_sum_or_loop.body nums n ans sum i =
      ok (ControlFlow.cont ((ans ||| x) ||| s, s, j)) := by
  have hU : i < n := h
  unfold subsequence_sum_or_loop.body
  rw [if_pos hU, hx]
  simp only [bind_ok, lift, hs, hi]

theorem loop_done (nums : Slice Std.I64) (ans sum : Std.I64) (n i : Std.Usize)
    (h : subsequence_sum_or_loop.body nums n ans sum i = ok (ControlFlow.done ans)) :
    subsequence_sum_or_loop nums ans sum n i = ok ans := by
  show Aeneas.Std.loop _ (ans, sum, i) = ok ans
  rw [Aeneas.Std.loop]
  simp only []
  rw [h]
  simp only [bind_ok]

theorem loop_cont (nums : Slice Std.I64) (ans sum : Std.I64) (n i : Std.Usize)
    (a : Std.I64) (s : Std.I64) (j : Std.Usize)
    (h : subsequence_sum_or_loop.body nums n ans sum i =
      ok (ControlFlow.cont (a, s, j))) :
    subsequence_sum_or_loop nums ans sum n i =
      subsequence_sum_or_loop nums a s n j := by
  show Aeneas.Std.loop _ (ans, sum, i) = subsequence_sum_or_loop nums a s n j
  rw [Aeneas.Std.loop]
  simp only []
  rw [h]
  simp only [bind_ok]
  rfl

/-- Element access for a valid index returns the array element with default `default`. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (h : (i : ℕ) < nums.val.length) :
    ∃ x : Std.I64, Slice.index_usize nums i = ok x ∧
      x.val = (nums.val.getD (i : ℕ) default) := by
  have hget : nums[i]? = some (nums.val.getD (i : ℕ) default) := by
    show (nums.val)[(i : ℕ)]? = some (nums.val.getD (i : ℕ) default)
    rw [getElem?_pos nums.val (i : ℕ) h, List.getElem_eq_getD default]
  unfold Slice.index_usize
  rw [hget]
  exact ⟨nums.val.getD (i : ℕ) default, rfl, rfl⟩

/-- `tryMk` of an in-range value returns `ok`. -/
theorem tryMk_eq_ok (a : ℕ) (h : a < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.tryMk UScalarTy.Usize a = ok (⟨a, h⟩ : Std.Usize) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h

/-- Incrementing a valid index by one returns the next index, provided it is in
range. -/
theorem usize_add_one_ok (i : Std.Usize)
    (h : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok (⟨(i : ℕ) + 1, h⟩ : Std.Usize) := by
  have heq : i + 1#usize = UScalar.add i (1#usize) := rfl
  rw [heq]
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]; exact h

/-- A list of integers whose every element lies in `[0, 10^9]` has sum at most
`length * 10^9`. -/
theorem sum_le_length_mul {L : List Int}
    (h : ∀ a ∈ L, 0 ≤ a ∧ a ≤ 1000000000) :
    L.sum ≤ (L.length : ℤ) * 1000000000 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self)
    have ht : ∀ b ∈ t, 0 ≤ b ∧ b ≤ 1000000000 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := ih ht
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith [ha.2, this]

/-- Strong induction invariant: if `i ≤ n`, the accumulator and partial sum are
divisible by `2^k`, every element is nonnegative, bounded by `10^9`, and the
partial sum stays below `2^63`, then the loop terminates with a result divisible
by `2^k`. -/
theorem loop_div (nums : Slice Std.I64) (k : ℕ) (hk : k ≤ 64)
    (hbdd : ∀ j : ℕ, j < nums.val.length →
      0 ≤ (nums.val.getD j default).val ∧ (nums.val.getD j default).val ≤ 1000000000)
    (htotal_lt : (nums.val.map (fun a => a.val)).sum < 2 ^ 63) :
    ∀ (m : ℕ) (i : Std.Usize) (ans sum : Std.I64),
      (i : ℕ) ≤ (nums.val.length) → (nums.val.length - (i : ℕ) = m) →
      (2 : ℤ) ^ k ∣ ans.val → (2 : ℤ) ^ k ∣ sum.val →
      sum.val = ((nums.val.map (fun a => a.val)).take (i : ℕ)).sum →
      (∀ j : ℕ, j < nums.val.length → (2 : ℤ) ^ k ∣ (nums.val.getD j default).val) →
      ∃ s : Std.I64, subsequence_sum_or_loop nums ans sum (Slice.len nums) i = ok s ∧
        (2 : ℤ) ^ k ∣ s.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i ans sum hle hm hdvd_acc hdvd_sum hsum_eq hevery
    by_cases hin : (i : ℕ) < (Slice.len nums : ℕ)
    · -- step case
      obtain ⟨x, hx_eq, hx_val⟩ := index_usize_eq nums i hin
      have hx_bdd := hbdd (i : ℕ) hin
      have hx_nn : (0:ℤ) ≤ x.val := by rw [hx_val]; exact hx_bdd.1
      have hx_le : x.val ≤ 1000000000 := by rw [hx_val]; exact hx_bdd.2
      set L := nums.val.map (fun a => a.val) with hL
      have hlenL : L.length = nums.val.length := by rw [hL, List.length_map]
      have hinL : (i : ℕ) < L.length := by rw [hlenL]; exact hin
      -- every element of nums.val is nonnegative
      have hnn : ∀ a : Std.I64, a ∈ nums.val → 0 ≤ a.val := by
        intro a ha
        obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
        have : a = nums.val.getD j default := by
          rw [← hja, List.getElem_eq_getD default]
        rw [this]; exact (hbdd j hj).1
      -- partial sum facts
      have htake_nn : (0:ℤ) ≤ (L.take (i:ℕ)).sum := by
        apply List.sum_nonneg; intro y hy
        have hyL : y ∈ L := List.mem_of_mem_take hy
        rw [hL] at hyL
        obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hyL
        rw [← hfa]; exact hnn a ha
      have hsum_take : sum.val = (L.take (i:ℕ)).sum := hsum_eq
      have hgetL : L[(i:ℕ)] = x.val := by
        show (nums.val.map (fun a => a.val))[(i:ℕ)] = x.val
        rw [List.getElem_map, List.getElem_eq_getD default, hx_val]
      have hsum_succ : (L.take ((i:ℕ)+1)).sum = (L.take (i:ℕ)).sum + x.val := by
        rw [List.sum_take_succ L (i:ℕ) hinL, hgetL]
      have hle_total : (L.take ((i:ℕ)+1)).sum ≤ L.sum := by
        apply List.Sublist.sum_le_sum (List.take_sublist _ _)
        intro a ha
        rw [hL] at ha
        obtain ⟨b, hb, hbf⟩ := List.mem_map.mp ha
        rw [← hbf]; exact hnn b hb
      -- sum + x ok
      have hrange_lo : (0 : ℤ) ≤ sum.val + x.val := by linarith [htake_nn]
      have hrange_hi : sum.val + x.val < 2 ^ 63 := by
        nlinarith [hsum_take, hsum_succ, hle_total, htotal_lt]
      obtain ⟨s, hs_eq, hs_val⟩ := add_eq_ok sum x hrange_lo hrange_hi
      -- i+1 ok
      have hnlt : (Slice.len nums : ℕ) < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax _
      have hbnd2 : (i : ℕ) + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      have hi1 : i + 1#usize = ok (⟨(i : ℕ) + 1, hbnd2⟩ : Std.Usize) :=
        usize_add_one_ok i hbnd2
      have hstep := loop_step nums ans sum (Slice.len nums) i x hin hx_eq hs_eq hi1
      -- divisibility facts
      have hdvd_x : (2 : ℤ) ^ k ∣ x.val := by
        rw [hx_val]; exact hevery (i : ℕ) hin
      have hdvd_s : (2 : ℤ) ^ k ∣ s.val := by
        rw [hs_val]; exact dvd_add hdvd_sum hdvd_x
      have hdvd_acc2 : (2 : ℤ) ^ k ∣ (ans ||| x ||| s).val := by
        apply dvd_or hk
        · exact dvd_or hk hdvd_acc hdvd_x
        · exact hdvd_s
      -- new sum equals take (i+1) sum
      have hsum_eq2 : s.val = (L.take ((i:ℕ)+1)).sum := by
        rw [hs_val, hsum_take, hsum_succ]
      -- apply IH at i+1
      have hlt2 : (i : ℕ) + 1 ≤ (Slice.len nums : ℕ) := by omega
      have hlenEq : (Slice.len nums : ℕ) = nums.val.length := rfl
      have hm2 : (Slice.len nums : ℕ) - ((⟨(i : ℕ) + 1, hbnd2⟩ : Std.Usize) : ℕ) = m - 1 := by
        have hge : (i:ℕ) + 1 ≤ (Slice.len nums : ℕ) := hlt2
        show (Slice.len nums : ℕ) - ((i:ℕ) + 1) = m - 1
        rw [hlenEq] at *
        omega
      obtain ⟨s', hs'_eq, hs'_dvd⟩ :=
        ih (m - 1) (by omega) (⟨(i : ℕ) + 1, hbnd2⟩ : Std.Usize) (ans ||| x ||| s) s
          hlt2 hm2 hdvd_acc2 hdvd_s hsum_eq2 hevery
      refine ⟨s', ?_, hs'_dvd⟩
      have hn_eq : subsequence_sum_or_loop nums ans sum (Slice.len nums) i =
          subsequence_sum_or_loop nums (ans ||| x ||| s) s (Slice.len nums)
            (⟨(i : ℕ) + 1, hbnd2⟩ : Std.Usize) := by
        rw [loop_cont nums ans sum (Slice.len nums) i (ans ||| x ||| s) s
          (⟨(i : ℕ) + 1, hbnd2⟩ : Std.Usize) hstep]
      rw [hn_eq]; exact hs'_eq
    · -- base case
      have hbody : subsequence_sum_or_loop.body nums (Slice.len nums) ans sum i
          = ok (ControlFlow.done ans) := by
        unfold subsequence_sum_or_loop.body
        have hlt : ¬ (i < Slice.len nums) := hin
        rw [if_neg hlt]
      have hdone := loop_done nums ans sum (Slice.len nums) i hbody
      exact ⟨ans, hdone, hdvd_acc⟩

/-- Injectivity of `CoInd.fold` for a coinductive functor. -/
theorem coind_fold_inj {F : Type _ → Type _} [Data.Coinductive.PF F]
    (x y : F (Data.Coinductive.CoInd F))
    (h : Data.Coinductive.CoInd.fold F x = Data.Coinductive.CoInd.fold F y) : x = y := by
  have := congrArg (fun z => Data.Coinductive.CoInd.unfold F z) h
  simpa only [Data.Coinductive.fold_unfold] using this

/-- `Result.ok` is injective. -/
theorem ok_inj {α} (a b : α)
    (h : (ok a : Result α) = ok b) : a = b := by
  unfold Aeneas.Std.Result at h
  have h2 : Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF RustEffect α)
      (Data.Coinductive.ITreeF.ret a) = Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF RustEffect α)
      (Data.Coinductive.ITreeF.ret b) := h
  have h3 := coind_fold_inj (F := Data.Coinductive.ITreeF RustEffect α)
    (Data.Coinductive.ITreeF.ret a) (Data.Coinductive.ITreeF.ret b) h2
  cases h3
  rfl

end Aegis.SubsequenceSumOr.Div

end -- Aegis.SubsequenceSumOr.Div

/-!
# Specifications of `Aegis.SubsequenceSumOr.subsequence_sum_or`

LeetCode problem `bitwise-or-of-all-subsequence-sums`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.SubsequenceSumOr

namespace AegisSpec.SubsequenceSumOr

def vals (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

def total (nums : Slice Std.I64) : Int := (vals nums).sum

def subsetSum (nums : Slice Std.I64) (S : Finset ℕ) : Int :=
  ∑ i ∈ S, (vals nums).getD i 0

def nthBit (x : Int) (b : ℕ) : Int := (x / 2 ^ b) % 2

def ior (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)

/-- Let T = sum_{i=0}^{n-1} nums[i]. For each subset S of the index set {0,...,n-1}, define sum(S) = sum_{i in S} nums[i], with the empty subset giving 0. The function returns a result r such that r >= 0 and, for every integer b with 0 <= b < 63, the b-th bit of r (that is, floor(r / 2^b) mod 2) is 1 if and only if there exists a subset S of {0,...,n-1} for which the b-th bit of sum(S) is 1. Equivalently, r is the bitwise OR of all values sum(S) over all subsets S of indices.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_1 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r ∧ 0 ≤ r.val ∧
      ∀ b : ℕ, b < 63 →
        (nthBit r.val b = 1 ↔
          ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
            nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the input satisfies the preconditions, the function returns a result r; it never fails (no panic, no out-of-bounds access, and no signed 64-bit overflow).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_2 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∃ r : Std.I64, subsequence_sum_or nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∃ r : Std.I64, subsequence_sum_or nums = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_3 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r → 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if 2^b > T where T = sum_{i=0}^{n-1} nums[i], then the b-th bit of r is 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_4 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → (2 : Int) ^ b > total nums → nthBit r.val b = 0) := by
  sorry

/-- Whenever the function returns a result r, if nums[i] = 0 for every i with 0 <= i < n, then r = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_5 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 = 0) → r.val = 0) := by
  sorry

/-- Whenever the function returns a result r, if n = 1, then r = nums[0].
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_6 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 1 → r.val = (vals nums).getD 0 0) := by
  sorry

/-- Whenever the function returns a result r, for every subset S of {0,...,n-1}, if sum(S) = sum_{i in S} nums[i], then (sum(S) | r) = r; equivalently, every bit that is 1 in sum(S) is also 1 in r.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_7 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1 := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ S : Finset ℕ, S ⊆ Finset.range nums.val.length →
        ∀ b : ℕ, b < 63 → nthBit (subsetSum nums S) b = 1 → nthBit r.val b = 1) := by
  sorry

/-- Whenever the function returns a result r, for every integer b with 0 <= b < 63, if the b-th bit of r is 1, then there exists a subset S of {0,...,n-1} such that the b-th bit of sum(S) = sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_8 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1 := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ b : ℕ, b < 63 → nthBit r.val b = 1 →
        ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧
          nthBit (subsetSum nums S) b = 1) := by
  sorry

/-- Whenever the function returns a result r, the 0-th bit of r is 1 if and only if there exists an index i with 0 <= i < n such that nums[i] is odd (nums[i] mod 2 = 1).
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_9 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      (nthBit r.val 0 = 1 ↔
        ∃ i : ℕ, i < nums.val.length ∧ (vals nums).getD i 0 % 2 = 1)) := by
  sorry

/-- Whenever the function returns a result r, for every integer k with 1 <= k < 63, if every nums[i] is divisible by 2^k (that is, nums[i] mod 2^k = 0 for all i with 0 <= i < n), then r mod 2^k = 0.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_10 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0 := by
  intro r hr k hk1 hk3 hevery_mod
  -- connect `getD` on `vals` with the underlying array element
  have hget : ∀ j : ℕ, (vals nums).getD j 0 = (nums.val.getD j default).val := by
    intro j
    show (nums.val.map (fun x => x.val)).getD j 0 = _
    have hdef : ((default : Std.I64).val) = (0 : Int) := rfl
    calc (nums.val.map (fun x => x.val)).getD j 0
        = (nums.val.map (fun x => x.val)).getD j ((default : Std.I64).val) := by rw [hdef]
      _ = (nums.val.getD j default).val := by
            exact List.getD_map nums.val default (fun x => x.val)
  -- array-element divisibility from the `vals` divisibility
  have hevery_dvd : ∀ j : ℕ, j < nums.val.length → (2 : ℤ) ^ k ∣ (nums.val.getD j default).val := by
    intro j hj
    have hm := hevery_mod j hj
    rw [hget j] at hm
    -- `hm : (nums.val.getD j default).val % 2 ^ k = 0`
    have : ((nums.val.getD j default).val) % (2 : ℤ) ^ k = 0 := by exact_mod_cast hm
    exact Int.dvd_of_emod_eq_zero this
  -- array-element bounds
  have hbdd' : ∀ j : ℕ, j < nums.val.length →
      0 ≤ (nums.val.getD j default).val ∧ (nums.val.getD j default).val ≤ 1000000000 := by
    intro j hj
    have hb := hbdd j hj
    rw [hget j] at hb
    exact hb
  -- bounds on every element of the underlying array
  have hmem_bdd : ∀ a : Std.I64, a ∈ nums.val →
      0 ≤ a.val ∧ a.val ≤ 1000000000 := by
    intro a ha
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha
    have hval : a = (nums.val.getD j default) := by
      rw [← hja, List.getElem_eq_getD default]
    rw [hval]
    exact hbdd' j hj
  -- total sum bound
  have htotal_lt : (nums.val.map (fun a => a.val)).sum < 2 ^ 63 := by
    have hbound := Aegis.SubsequenceSumOr.Div.sum_le_length_mul
      (L := nums.val.map (fun a => a.val))
      (by
        intro a ha
        obtain ⟨b, hb, hbf⟩ := List.mem_map.mp ha
        rw [← hbf]; exact hmem_bdd b hb)
    have hlen : (nums.val.map (fun a => a.val)).length = nums.val.length := by
      simp [List.length_map]
    rw [hlen] at hbound
    have hlenle : (nums.val.length : ℤ) ≤ 100000 := by exact_mod_cast hn2
    have : (nums.val.map (fun a => a.val)).sum ≤ 100000 * 1000000000 := by
      calc (nums.val.map (fun a => a.val)).sum
          ≤ (nums.val.length : ℤ) * 1000000000 := hbound
        _ ≤ 100000 * 1000000000 := by nlinarith [hlenle]
    have hlt : (100000 * 1000000000 : ℤ) < 2 ^ 63 := by norm_num
    linarith
  -- run the invariant with `ans = sum = 0`, `i = 0`, measure `= length`
  have hdefval : ((default : Std.I64).val) = (0 : Int) := rfl
  have hdefidx : ((default : Std.Usize) : ℕ) = 0 := rfl
  obtain ⟨s, hloop, hdvd_s⟩ :=
    Aegis.SubsequenceSumOr.Div.loop_div nums k (by omega) hbdd' htotal_lt
      (nums.val.length) default default default
      (Nat.zero_le _)
      (by rw [hdefidx]; exact Nat.sub_zero _)
      (by rw [hdefval]; exact dvd_zero _)
      (by rw [hdefval]; exact dvd_zero _)
      (by rw [hdefval]; simp)
      hevery_dvd
  -- identify `s` with `r`
  have hrs : s = r := by
    have heq : subsequence_sum_or_loop nums default default (Slice.len nums) default
        = ok s := hloop
    have hunfold : subsequence_sum_or nums
        = subsequence_sum_or_loop nums default default (Slice.len nums) default := rfl
    have hsr : ok s = ok r := heq.symm.trans (hunfold.symm.trans hr)
    exact Aegis.SubsequenceSumOr.Div.ok_inj s r hsr
  rw [hrs] at hdvd_s
  -- conclude
  exact Int.emod_eq_zero_of_dvd hdvd_s

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ k : ℕ, 1 ≤ k → k < 63 →
        (∀ i : ℕ, i < nums.val.length → (vals nums).getD i 0 % 2 ^ k = 0) →
          r.val % 2 ^ k = 0) := by
  sorry

/-- Whenever the function returns a result r, for every index j with 0 <= j < n and nums[j] = 0, and for every integer b with 0 <= b < 63, the b-th bit of r is 1 if and only if there exists a subset S of {0,...,n-1} \ {j} such that the b-th bit of sum_{i in S} nums[i] is 1.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_11 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      ∀ j : ℕ, j < nums.val.length → (vals nums).getD j 0 = 0 →
        ∀ b : ℕ, b < 63 →
          (nthBit r.val b = 1 ↔
            ∃ S : Finset ℕ, S ⊆ Finset.range nums.val.length ∧ j ∉ S ∧
              nthBit (subsetSum nums S) b = 1)) := by
  sorry

/-- Whenever the function returns a result r, if n = 2, then r = nums[0] | nums[1] | (nums[0] + nums[1]), where | denotes bitwise OR.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. Under these constraints the total sum of nums is at most 10^14, so all subset sums fit in signed 64-bit integers. -/
theorem spec_12 (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000) :
    ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0) := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000), ∀ r : Std.I64, subsequence_sum_or nums = ok r →
      nums.val.length = 2 →
        r.val = ior (ior ((vals nums).getD 0 0) ((vals nums).getD 1 0))
          ((vals nums).getD 0 0 + (vals nums).getD 1 0)) := by
  sorry

/-- Let p be any permutation of {0,...,n-1}, and define nums' by nums'[i] = nums[p(i)]. If the function returns r on nums and returns r' on nums', then r = r'. Equivalently, the result depends only on the multiset of values in nums, not on their order.
  Preconditions: Let n = len(nums). Assume 1 <= n <= 100000 and for every integer i with 0 <= i < n, 0 <= nums[i] <= 1000000000. -/
theorem spec_13 (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')) :
    ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (nums nums' : Slice Std.I64)
    (hn1 : 1 ≤ nums.val.length) (hn2 : nums.val.length ≤ 100000)
    (hbdd : ∀ i : ℕ, i < nums.val.length →
      0 ≤ (vals nums).getD i 0 ∧ (vals nums).getD i 0 ≤ 1000000000)
    (hperm : (vals nums).Perm (vals nums')), ∀ r r' : Std.I64, subsequence_sum_or nums = ok r →
      subsequence_sum_or nums' = ok r' → r.val = r'.val) := by
  sorry

end AegisSpec.SubsequenceSumOr
