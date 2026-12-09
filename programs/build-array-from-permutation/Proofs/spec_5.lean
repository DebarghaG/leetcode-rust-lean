import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_5` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArrayChar

/-!
# Characterization of `build_array_loop`

We prove that `build_array_loop nums n ans i` returns `ok v` where `v.val` is the
concatenation of `ans.val` and the list of values pushed, in order, while
iterating the index from `i` up to (but not including) `n`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BuildArrayChar

/-- One unfolding step of the Aeneas `loop`. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x; match r with
        | cont x => Aeneas.Std.loop body x
        | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- Usize-indexed total element access equals Nat-indexed total access. -/
theorem getElem_uNat (l : List Std.I64) (idx : Std.Usize) :
    l[idx]! = l[idx.val]! := by
  have key : l[idx]! = (l[idx.val]?.getD default) := rfl
  rw [key, ← List.getElem!_eq_getElem?_getD]

/-- The integer value stored at position `j` of the built array:
    `nums[nums[j]]` using zero-based nat indexing, with `0` for out-of-range indices. -/
def valAt (nums : Slice Std.I64) (j : Nat) : Std.I64 :=
  if h : j < nums.val.length then nums.val[(nums.val[j]!).val.toNat]! else ⟨0⟩

/-- The list of values pushed while iterating from index `a` to `n`. -/
def seqList (nums : Slice Std.I64) (n a : Nat) : List Std.I64 :=
  (List.range (n - a)).map (fun k => valAt nums (a + k))

/-- The length of `seqList` is `n - a`. -/
theorem seqList_length (nums : Slice Std.I64) (n a : Nat) :
    (seqList nums n a).length = n - a := by
  unfold seqList
  rw [List.length_map, List.length_range]

/-- Accessing `seqList` at an in-range index gives the value at that index. -/
theorem seqList_getElem (nums : Slice Std.I64) (n a i : Nat) (hi : i < n - a) :
    (seqList nums n a)[i]! = valAt nums (a + i) := by
  unfold seqList
  have hlt : i < ((List.range (n - a)).map (fun k => valAt nums (a + k))).length := by
    rw [List.length_map, List.length_range]; exact hi
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem_map, List.getElem_range]
  rfl

/-- The pushed-value list starting at `a` conses the value at `a`, when `a < n`. -/
theorem seqList_cons (nums : Slice Std.I64) (n a : Nat) (ha : a < n) :
    seqList nums n a = valAt nums a :: seqList nums n (a + 1) := by
  unfold seqList
  have hsplit : n - a = (n - (a + 1)) + 1 := by omega
  rw [hsplit, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.add_zero]
  congr 1
  omega

/-- index_usize evaluates to `ok` when the index is in range. -/
theorem index_usize_in (nums : Slice Std.I64) (j : Std.Usize) (hj : j.val < nums.val.length) :
    Slice.index_usize nums j = ok (nums.val[j.val]!) := by
  unfold Slice.index_usize
  have hq : nums[j]? = some (nums.val[j.val]!) := by
    rw [show nums[j]? = nums.val[j.val]? from rfl, List.getElem?_eq_getElem hj]
    congr 1
    exact (List.Inhabited_getElem_eq_getElem! _ _ hj)
  rw [hq]

/-- The value of a cast `I64 → Usize` when the value is small. -/
theorem hcast_val_small (x : Std.I64) (hx : 0 ≤ x.val ∧ x.val < 2 ^ System.Platform.numBits) :
    (Std.IScalar.hcast Std.UScalarTy.Usize x).val = x.val.toNat := by
  have hval : (Std.IScalar.hcast Std.UScalarTy.Usize x).val = (x.val % 2 ^ System.Platform.numBits).toNat := rfl
  have hlt : x.val < (2 : ℤ) ^ System.Platform.numBits := hx.2
  have hmod : x.val % (2 : ℤ) ^ System.Platform.numBits = x.val :=
    Int.emod_eq_of_lt hx.1 hlt
  rw [hval, hmod]

/-- 32 ≤ numBits. -/
theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  have key : System.Platform.numBits = (System.Platform.getNumBits ()).1 := rfl
  rw [key]
  obtain ⟨b, hb⟩ := System.Platform.getNumBits ()
  rcases hb with h | h <;> subst h <;> norm_num

/-- A small constant bound on the size of `Usize`: `1001 < 2 ^ numBits`. -/
theorem usize_small_bound : 1001 < 2 ^ UScalarTy.Usize.numBits := by
  have h32 : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
    have hge : (32 : ℕ) ≤ System.Platform.numBits := numBits_ge
    have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [heq]; exact hge
  have hle : (2:ℕ)^32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply pow_le_pow_right₀ (by norm_num) h32
  have : (1001 : ℕ) < 2 ^ 32 := by norm_num
  omega

/-- The Result-monad addition of two Usize values, when their sum is small,
    returns `ok` with the obvious value. -/
theorem uscalar_add_ok (a b : Std.Usize)
    (hlt : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    (a + b : Result (Std.UScalar UScalarTy.Usize)) =
      ok ⟨a.val + b.val, hlt⟩ := by
  show UScalar.add a b = _
  show UScalar.tryMk UScalarTy.Usize (↑a + ↑b) = _
  unfold UScalar.tryMk
  show Std.Result.ofOption (UScalar.tryMkOpt UScalarTy.Usize (↑a + ↑b)) integerOverflow = _
  unfold UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · show decide (_ < 2 ^ UScalarTy.Usize.numBits) = true
    rw [decide_eq_true_eq]
    exact hlt

/-- One step of the loop body, for `i < n`. -/
theorem body_step (nums : Slice Std.I64) (n : Std.Usize) (hn : n.val = nums.val.length)
    (hlen : nums.val.length ≤ 1000)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize)
    (h : i.val < n.val)
    (h32 : ans.val.length + 1 ≤ Std.U32.max)
    (hbnd : 0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int)) :
    ∃ v : alloc.vec.Vec Std.I64,
      v.val = ans.val ++ [valAt nums i.val] ∧
      Aegis.BuildArray.build_array_loop.body nums n ans i =
        ok (ControlFlow.cont (v, ⟨i.val + 1, by
          have hi_le : i.val < n.val := h
          have hn_le : n.val ≤ 1000 := by rw [hn]; exact hlen
          have hb := usize_small_bound
          omega⟩)) := by
  have idx_in : ∀ j : Std.Usize, j.val < nums.val.length →
      Slice.index_usize nums j = ok (nums.val[j.val]!) := fun j hj => index_usize_in nums j hj
  -- inner index value
  have hinner : ((nums.val[i]!).val.toNat : Nat) < nums.val.length := by
    have h2 := hbnd.2
    have h3 := hn
    omega
  set idx : Std.Usize := (IScalar.hcast .Usize (nums.val[i]!)) with hidx
  have hbnd_small : (nums.val[i]!).val < (2 : ℤ) ^ System.Platform.numBits := by
    have h32 : (32 : ℕ) ≤ System.Platform.numBits := numBits_ge
    have hle : (2:ℤ)^32 ≤ 2 ^ System.Platform.numBits := by
      apply pow_le_pow_right₀ (by norm_num) h32
    have hval_lt : (nums.val[i]!).val < 1000 := by
      have := hbnd.2; omega
    have hbound : (1000 : ℤ) ≤ (2:ℤ)^32 := by norm_num
    calc (nums.val[i]!).val < 1000 := hval_lt
      _ ≤ (2:ℤ)^32 := hbound
      _ ≤ (2:ℤ)^ System.Platform.numBits := hle
  have hidxval : idx.val = (nums.val[i]!).val.toNat := by
    rw [hidx]; exact hcast_val_small _ ⟨hbnd.1, hbnd_small⟩
  have hidx_lt : idx.val < nums.val.length := by rw [hidxval]; exact hinner
  -- push
  obtain ⟨vp, hpush, hvpval⟩ :
      ∃ v : alloc.vec.Vec Std.I64,
        alloc.vec.Vec.push ans (nums.val[idx.val]!) = ok v ∧ v.val = ans.val ++ [nums.val[idx.val]!] := by
    unfold alloc.vec.Vec.push
    simp only
    rw [dif_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
    exact ⟨_, rfl, by rw [alloc.vec.Vec.from_val, List.concat_eq_append]⟩
  -- valAt equals the pushed value
  have hi : i.val < nums.val.length := hn ▸ h
  have hidxval_nat : idx.val = (nums.val[i.val]!).val.toNat := by
    rw [hidxval, getElem_uNat]
  have hvalAt : valAt nums i.val = nums.val[idx.val]! := by
    show valAt nums i.val = nums.val[idx.val]!
    unfold valAt
    rw [dif_pos hi, hidxval_nat]
  -- body reduces in one step; determine w from reduction
  have hin : i < n := h
  have hw_lt : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
    have hn_le : n.val ≤ 1000 := by rw [hn]; exact hlen
    have hi_le : i.val < n.val := h
    have hb := usize_small_bound
    omega
  refine ⟨vp, ?_, ?_⟩
  · rw [hvpval, hvalAt]
  · have hbody_eq : Aegis.BuildArray.build_array_loop.body nums n ans i =
        ok (ControlFlow.cont (vp, (⟨i.val + 1, hw_lt⟩ : Std.Usize))) := by
      unfold Aegis.BuildArray.build_array_loop.body
      rw [if_pos hin, index_usize_in nums i hi]
      simp only [bind_ok, lift]
      rw [show (IScalar.hcast UScalarTy.Usize ((nums.val[i.val]!))) = idx by
        rw [hidx, getElem_uNat]]
      rw [index_usize_in nums idx hidx_lt]
      simp only [bind_ok]
      rw [hpush]
      simp only [bind_ok]
      -- reduce `i + 1#usize` to an explicit `ok`
      have hone_val : (⟨1, by
          have hb := usize_small_bound; omega⟩ : Std.Usize).val = 1 := rfl
      have hsum_small : i.val + (⟨1, by
          have hb := usize_small_bound; omega⟩ : Std.Usize).val < 2 ^ UScalarTy.Usize.numBits := by
        have hi_le : i.val < n.val := h
        have hn_le : n.val ≤ 1000 := by rw [hn]; exact hlen
        have hb := usize_small_bound
        rw [hone_val]
        omega
      have hadd_eq : (i + 1#usize : Result (Std.UScalar UScalarTy.Usize)) =
          ok ⟨i.val + (⟨1, by
            have hb := usize_small_bound; omega⟩ : Std.Usize).val, hsum_small⟩ :=
        uscalar_add_ok i ⟨1, by
          have hb := usize_small_bound; omega⟩ hsum_small
      rw [hadd_eq]
      simp only [bind_ok]
      rfl
    exact hbody_eq

/-- Characterization of `build_array_loop`: starting from index `i` with accumulator `ans`,
    the loop terminates with `ok v` whose underlying list is `ans.val` followed by the
    values pushed, i.e. `seqList nums n i.val`. -/
theorem build_array_loop_eq (nums : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = nums.val.length)
    (hlen : nums.val.length ≤ 1000)
    (ans : alloc.vec.Vec Std.I64) (i : Std.Usize) (hi : i.val ≤ n.val)
    (hlensum : ans.val.length + (n.val - i.val) ≤ Std.U32.max)
    (hbnd : ∀ k : Nat, i.val ≤ k → k < n.val →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int)) :
    ∃ v : alloc.vec.Vec Std.I64,
      v.val = ans.val ++ seqList nums n i.val ∧
      Aegis.BuildArray.build_array_loop nums n ans i = ok v := by
  -- induction on the number of remaining iterations
  generalize hm : n.val - i.val = m
  induction m generalizing ans i with
  | zero =>
    -- i.val = n.val, loop terminates immediately
    have hin : i.val = n.val := by omega
    refine ⟨ans, ?_, ?_⟩
    · have : seqList nums n i.val = [] := by
        unfold seqList
        have : n - i.val = 0 := by omega
        rw [this]; simp
      rw [this, List.append_nil]
    · -- build_array_loop = loop body' (ans,i); body' (ans,i) = done since i not < n
      have hnot : ¬ (i < n) := fun hlt => by
        have : i.val < n.val := hlt
        omega
      have hbody : Aegis.BuildArray.build_array_loop.body nums n ans i =
          ok (ControlFlow.done ans) := by
        unfold Aegis.BuildArray.build_array_loop.body
        rw [if_neg hnot]
      rw [Aegis.BuildArray.build_array_loop, loop_eq]
      simp only [bind_ok]
      rw [hbody]
      simp
  | succ m ih =>
    -- i.val < n.val
    have hi_lt : i.val < n.val := by omega
    have h32 : ans.val.length + 1 ≤ Std.U32.max := by omega
    have hbnd_i : 0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int) := by
      have h := hbnd i.val (le_refl _) hi_lt
      have he : nums.val[i]! = nums.val[i.val]! := getElem_uNat nums.val i
      rw [he]; exact h
    obtain ⟨vp, hvpval, hbody⟩ := body_step nums n hn hlen ans i hi_lt h32 hbnd_i
    -- next index
    set i' : Std.Usize := (⟨i.val + 1, by
        have hn_le : n.val ≤ 1000 := by rw [hn]; exact hlen
        have hb := usize_small_bound
        omega⟩ : Std.Usize) with hi'
    have hi'_val : i'.val = i.val + 1 := rfl
    have hlt' : i'.val ≤ n.val := by rw [hi'_val]; omega
    have hlensum' : vp.val.length + (n.val - i'.val) ≤ Std.U32.max := by
      have hvp_len : vp.val.length = ans.val.length + 1 := by
        rw [hvpval, List.length_append]; rfl
      rw [hvp_len, hi'_val]; omega
    have hbnd' : ∀ k : Nat, i'.val ≤ k → k < n.val →
        0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int) := by
      intro k hk1 hk2
      exact hbnd k (by omega) hk2
    -- rewrite the loop one step
    have hloop_eq : Aegis.BuildArray.build_array_loop nums n ans i =
        Aegis.BuildArray.build_array_loop nums n vp i' := by
      rw [Aegis.BuildArray.build_array_loop, loop_eq]
      simp only [bind_ok]
      rw [hbody]
      simp only [bind_ok]
      rfl
    rw [hloop_eq]
    have hm' : n.val - i'.val = m := by rw [hi'_val]; omega
    obtain ⟨v, hvval, hvloop⟩ := ih vp i' hlt' hlensum' hbnd' hm'
    refine ⟨v, ?_, hvloop⟩
    rw [hvval, hvpval]
    -- seqList nums n i.val = valAt nums i.val :: seqList nums n (i.val+1)
    rw [seqList_cons nums n i.val hi_lt]
    rw [hi'_val, List.append_assoc]
    rfl

/-- Characterization of `build_array`: if it returns `ok r`, then `r.val` is exactly the
    sequence of pushed values starting from index `0`. -/
theorem build_array_eq_seqList (nums : Slice Std.I64)
    (hlen : nums.val.length ≤ 1000)
    (hbnd : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int))
    (r : alloc.vec.Vec Std.I64)
    (hr : Aegis.BuildArray.build_array nums = ok r) :
    r.val = seqList nums (Slice.len nums).val 0 := by
  have hn : (Slice.len nums).val = nums.val.length := rfl
  have hi : (0#usize : Std.Usize).val ≤ (Slice.len nums).val := Nat.zero_le _
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  have hmax : (1000 : Nat) ≤ Std.U32.max := by
    rw [Std.U32.max_def, Std.U32.numBits_eq]; norm_num
  have hlensum : (alloc.vec.Vec.new Std.I64).val.length +
      ((Slice.len nums).val - (0#usize : Std.Usize).val) ≤ Std.U32.max := by
    have h0 : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    rw [h0, hz, hn]; omega
  have hbnd' : ∀ k : Nat, (0#usize : Std.Usize).val ≤ k → k < (Slice.len nums).val →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int) := by
    intro k _ hk
    rw [hn] at hk
    exact hbnd k hk
  obtain ⟨v, hvval, hvloop⟩ :=
    build_array_loop_eq nums (Slice.len nums) hn hlen (alloc.vec.Vec.new Std.I64) (0#usize) hi hlensum hbnd'
  -- build_array unfolds to build_array_loop with n = Slice.len nums, ans = new, i = 0
  have hbuild : Aegis.BuildArray.build_array nums =
      Aegis.BuildArray.build_array_loop nums (Slice.len nums) (alloc.vec.Vec.new Std.I64) (0#usize) := rfl
  rw [hbuild] at hr
  rw [hvloop] at hr
  have hrval : r.val = v.val := by
    have : v = r := by
      have := hr
      rw [Result.ok.injEq] at this
      exact this
    rw [this]
  rw [hrval, hvval]
  have hnew : (alloc.vec.Vec.new Std.I64).val = [] := rfl
  rw [hnew, List.nil_append, hn, hz]

/-- For an in-range index `k`, `valAt nums k` is `nums[nums[k]]`. -/
theorem valAt_eq (nums : Slice Std.I64) (k : Nat) (hk : k < nums.val.length) :
    valAt nums k = nums.val[(nums.val[k]!).val.toNat]! := by
  unfold valAt
  rw [dif_pos hk]

/-- If the values at two in-range indices are equal, the indices are equal
    (injectivity of a permutation-like lookup). -/
theorem idx_eq_of_vals_eq (nums : Slice Std.I64)
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val)
    (a b : Nat) (ha : a < nums.val.length) (hb : b < nums.val.length)
    (heq : nums.val[a]! = nums.val[b]!) : a = b := by
  by_contra hne
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hinj a b ha hb hlt (by rw [heq])
  · have hlt : b < a := by omega
    exact hinj b a hb ha hlt (by rw [heq])

/-- `valAt` is injective on the in-range indices of a permutation. -/
theorem valAt_ne (nums : Slice Std.I64)
    (hbnd : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int))
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val)
    (i j : Nat) (hi : i < nums.val.length) (hj : j < nums.val.length)
    (hij : i ≠ j) : valAt nums i ≠ valAt nums j := by
  intro hcontra
  rw [valAt_eq nums i hi, valAt_eq nums j hj] at hcontra
  -- the outer lookup values are equal; indices f(i), f(j) are in range
  have hfi : (nums.val[i]!).val.toNat < nums.val.length := by
    have := hbnd i hi; omega
  have hfj : (nums.val[j]!).val.toNat < nums.val.length := by
    have := hbnd j hj; omega
  -- equal values ⟹ equal indices into nums
  have hf_eq : (nums.val[i]!).val.toNat = (nums.val[j]!).val.toNat :=
    idx_eq_of_vals_eq nums hinj _ _ hfi hfj hcontra
  -- but then the inner values are equal ⟹ i = j
  have hval_eq : nums.val[i]! = nums.val[j]! := by
    have hi' := hbnd i hi
    have hj' := hbnd j hj
    have hval : (nums.val[i]!).val = (nums.val[j]!).val := by omega
    exact IScalar.val_eq_imp _ _ hval
  exact hij (idx_eq_of_vals_eq nums hinj i j hi hj hval_eq)

end Aegis.BuildArrayChar

end -- Aegis.BuildArrayChar

/-!
# Specifications of `Aegis.BuildArray.build_array`

LeetCode problem `build-array-from-permutation`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.BuildArray

  def countOcc (l : List I64) (v : Int) : Nat :=
    l.countP (fun x => decide (x.val = v))

  /-- The function returns a result r, len(r) = len(nums), and for every i with 0 <= i < len(nums), r[i] = nums[nums[i]].
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_1 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∃ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r ∧
        r.val.length = nums.val.length ∧
        ∀ i : Nat, i < nums.val.length →
          (r.val[i]!).val = (nums.val[(nums.val[i]!).val.toNat]!).val := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∃ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r ∧
          r.val.length = nums.val.length ∧
          ∀ i : Nat, i < nums.val.length →
            (r.val[i]!).val = (nums.val[(nums.val[i]!).val.toNat]!).val) := by
    sorry

  /-- The function returns a result r (it does not fail, panic, return an error, or leave the result undefined) for every input satisfying the preconditions.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_2 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∃ r : alloc.vec.Vec I64, Aegis.BuildArray.build_array nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∃ r : alloc.vec.Vec I64, Aegis.BuildArray.build_array nums = ok r) := by
    sorry

  /-- Whenever the function returns a result r, len(r) = len(nums).
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_3 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r → r.val.length = nums.val.length := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r → r.val.length = nums.val.length) := by
    sorry

  /-- Whenever the function returns a result r, for every i with 0 <= i < len(r), 0 <= r[i] < len(nums).
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_4 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i : Nat, i < r.val.length →
            0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < (nums.val.length : Int) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i : Nat, i < r.val.length →
              0 ≤ (r.val[i]!).val ∧ (r.val[i]!).val < (nums.val.length : Int)) := by
    sorry

  /-- Whenever the function returns a result r, for every i and j with 0 <= i < j < len(r), r[i] != r[j].
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_5 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i j : Nat, i < r.val.length → j < r.val.length → i < j →
            (r.val[i]!).val ≠ (r.val[j]!).val := by
    intro r hr i j hi hj hij
    -- r.val is the sequence of pushed values starting from index 0
    have hreq : r.val = Aegis.BuildArrayChar.seqList nums (Slice.len nums).val 0 :=
      Aegis.BuildArrayChar.build_array_eq_seqList nums hnums_le hnums_bounds r hr
    have hn : (Slice.len nums).val = nums.val.length := rfl
    -- lengths
    have hrlen : r.val.length = nums.val.length := by
      rw [hreq, Aegis.BuildArrayChar.seqList_length, hn, Nat.sub_zero]
    have hi_n : i < nums.val.length := by rw [← hrlen]; exact hi
    have hj_n : j < nums.val.length := by rw [← hrlen]; exact hj
    -- evaluate the two entries
    have hei : r.val[i]! = Aegis.BuildArrayChar.valAt nums i := by
      rw [hreq, Aegis.BuildArrayChar.seqList_getElem nums (Slice.len nums).val 0 i (by
        rw [hn, Nat.sub_zero]; exact hi_n)]
      simp
    have hej : r.val[j]! = Aegis.BuildArrayChar.valAt nums j := by
      rw [hreq, Aegis.BuildArrayChar.seqList_getElem nums (Slice.len nums).val 0 j (by
        rw [hn, Nat.sub_zero]; exact hj_n)]
      simp
    rw [hei, hej]
    intro hcontra
    exact Aegis.BuildArrayChar.valAt_ne nums hnums_bounds hnums_inj i j hi_n hj_n
      (ne_of_lt hij) (IScalar.val_eq_imp _ _ hcontra)

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i j : Nat, i < r.val.length → j < r.val.length → i < j →
              (r.val[i]!).val ≠ (r.val[j]!).val) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v with 0 <= v < len(nums), there exists an index i with 0 <= i < len(r) such that r[i] = v.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_6 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ v : Int, 0 ≤ v → v < (nums.val.length : Int) →
            ∃ i : Nat, i < r.val.length ∧ (r.val[i]!).val = v := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ v : Int, 0 ≤ v → v < (nums.val.length : Int) →
              ∃ i : Nat, i < r.val.length ∧ (r.val[i]!).val = v) := by
    sorry

  /-- Whenever the function returns a result r, for every i with 0 <= i < len(nums), if nums[i] = i then r[i] = i.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_7 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i : Nat, i < nums.val.length →
            (nums.val[i]!).val = (i : Int) → (r.val[i]!).val = (i : Int) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i : Nat, i < nums.val.length →
              (nums.val[i]!).val = (i : Int) → (r.val[i]!).val = (i : Int)) := by
    sorry

  /-- Whenever the function returns a result r, if for every i with 0 <= i < len(nums) we have nums[nums[i]] = i, then for every i with 0 <= i < len(nums), r[i] = i.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_8 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          (∀ i : Nat, i < nums.val.length →
            (nums.val[(nums.val[i]!).val.toNat]!).val = (i : Int)) →
            ∀ i : Nat, i < nums.val.length → (r.val[i]!).val = (i : Int) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            (∀ i : Nat, i < nums.val.length →
              (nums.val[(nums.val[i]!).val.toNat]!).val = (i : Int)) →
              ∀ i : Nat, i < nums.val.length → (r.val[i]!).val = (i : Int)) := by
    sorry

  /-- Whenever the function returns a result r, for every integer v, the number of indices i with 0 <= i < len(r) and r[i] = v equals the number of indices i with 0 <= i < len(nums) and nums[i] = v.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_9 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ v : Int, countOcc r.val v = countOcc nums.val v := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ v : Int, countOcc r.val v = countOcc nums.val v) := by
    sorry

  /-- Whenever the function returns a result r, for every i and j with 0 <= i < len(nums), 0 <= j < len(nums), if nums[i] = j and nums[j] = i, then r[i] = i and r[j] = j.
    Preconditions: nums is a zero-based permutation: 1 <= len(nums) <= 1000; for every i with 0 <= i < len(nums), 0 <= nums[i] < len(nums); and for every i, j with 0 <= i < j < len(nums), nums[i] != nums[j]. -/
  theorem spec_10 (nums : Slice I64)
      (hnums_pos : 1 ≤ nums.val.length)
      (hnums_le : nums.val.length ≤ 1000)
      (hnums_bounds : ∀ i : Nat, i < nums.val.length →
        0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
      (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
        (nums.val[i]!).val ≠ (nums.val[j]!).val) :
      ∀ r : alloc.vec.Vec I64,
        Aegis.BuildArray.build_array nums = ok r →
          ∀ i j : Nat, i < nums.val.length → j < nums.val.length →
            (nums.val[i]!).val = (j : Int) → (nums.val[j]!).val = (i : Int) →
              (r.val[i]!).val = (i : Int) ∧ (r.val[j]!).val = (j : Int) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice I64)
        (hnums_pos : 1 ≤ nums.val.length)
        (hnums_le : nums.val.length ≤ 1000)
        (hnums_bounds : ∀ i : Nat, i < nums.val.length →
          0 ≤ (nums.val[i]!).val ∧ (nums.val[i]!).val < (nums.val.length : Int))
        (hnums_inj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
          (nums.val[i]!).val ≠ (nums.val[j]!).val), ∀ r : alloc.vec.Vec I64,
          Aegis.BuildArray.build_array nums = ok r →
            ∀ i j : Nat, i < nums.val.length → j < nums.val.length →
              (nums.val[i]!).val = (j : Int) → (nums.val[j]!).val = (i : Int) →
                (r.val[i]!).val = (i : Int) ∧ (r.val[j]!).val = (j : Int)) := by
    sorry

  end AegisSpec.BuildArray
