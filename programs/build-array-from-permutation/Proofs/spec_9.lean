import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_9` (build-array-from-permutation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.BuildArray.BuildArrayLoop

/-!
Characterization of `build_array_loop` and `build_array`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.BuildArray

open Result

/-- Value pushed when processing index `i` in the loop body. -/
noncomputable def pushVal (nums : Slice Std.I64) (i : Usize) : Std.I64 :=
  nums.val[(nums.val[i]!).toNat]!

/-- Pushed value indexed by a `Nat` index `k < n`. -/
def pushValNat (nums : Slice Std.I64) (n : Nat) (k : Nat) : Std.I64 :=
  if h : k < n then nums.val[(nums.val[(⟨k, h⟩ : Fin n).val]!).toNat]! else ⟨0⟩

/-- The list of values pushed starting from index `s`, of length `m`. -/
noncomputable def loopList (nums : Slice Std.I64) (n : Nat) (s m : Nat) : List Std.I64 :=
  List.ofFn (fun j : Fin m => pushValNat nums n (s + j.val))

/-- The list of values pushed starting from index `s`, of length `m`. -/
theorem loopList_zero (nums : Slice Std.I64) (n s : Nat) :
    loopList nums n s 0 = [] := by
  unfold loopList
  rfl

/-- The cons unfolding of `loopList`. -/
theorem loopList_succ (nums : Slice Std.I64) (n s m : Nat) :
    loopList nums n s (m + 1) =
      pushValNat nums n s :: loopList nums n (s + 1) m := by
  unfold loopList
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, Nat.add_zero]
  congr 1
  have hfun : (fun i : Fin m => pushValNat nums n (s + (Fin.succ i).val))
      = (fun j : Fin m => pushValNat nums n ((s + 1) + j.val)) := by
    funext i
    congr 1
    show s + (i.val + 1) = s + 1 + i.val
    omega
  rw [hfun]

/-- The successor arithmetic in the loop body. -/
theorem add_one_eq (i : Usize) :
    i + 1#usize = UScalar.tryMk (UScalarTy.Usize) (i.val + 1) := rfl

/-- When there is room, the loop successor has value `i.val + 1`. -/
theorem add_one_ok (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    i + 1#usize = ok ⟨i.val + 1, h⟩ := by
  rw [add_one_eq]
  have hb : UScalar.check_bounds UScalarTy.Usize (i.val + 1) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq]
    exact h
  unfold UScalar.tryMk UScalar.tryMkOpt
  simp only [hb, if_true]
  rfl

theorem index_usize_eq (nums : Slice Std.I64) (k : Usize) (hk : k.val < nums.val.length) :
    Slice.index_usize nums k = ok (nums.val[k.val]!) := by
  unfold Slice.index_usize
  have h2 : nums[k]? = some (nums.val[k.val]) :=
    List.getElem?_eq_getElem hk
  rw [h2]
  have h3 : nums.val[k.val]! = nums.val[k.val] :=
    List.getElem!_of_getElem? h2
  rw [h3]

/-- The underlying list of `Vec.from l h` is `l`. -/
theorem from_val_eq (l : List Std.I64) (h : l.length ≤ Usize.max) :
    (alloc.vec.Vec.from l h).val = l := by
  show (Data.ListN.ListN.fromList l).toList = l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, List.length_cons,
      List.cons_eq_cons, true_and]
    refine ih ?_
    have := h; simp only [List.length_cons] at this; omega

/-- The value of a `lift` is the lifted value. -/
theorem lift_ok (x : α) : lift x = ok x := rfl

/-- Usize-indexed access equals Nat-indexed access on the underlying list. -/
theorem getElem_eq (nums : Slice Std.I64) (i : Std.Usize) (h : i.val < nums.val.length) :
    nums.val[i]! = nums.val[i.val]! := by
  show (nums.val[i.val]?.getD default) = nums.val[i.val]!
  rw [List.getElem?_eq_getElem h]
  rw [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h]

/-- The `hcast` value for a nonnegative small `I64`. -/
theorem hcast_val (i1 : IScalar IScalarTy.I64) (h0 : 0 ≤ i1.val)
    (hlt : i1.val < 2 ^ 16) :
    (IScalar.hcast (src_ty := IScalarTy.I64) .Usize i1).val = i1.val.toNat := by
  show (BitVec.signExtend UScalarTy.Usize.numBits i1.bv).toNat = i1.val.toNat
  have hval : i1.val = i1.bv.toInt := rfl
  have hw : UScalarTy.Usize.numBits ≤ 64 := by
    show System.Platform.numBits ≤ 64; exact System.Platform.numBits_le
  have hbn : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
    show (32 : ℕ) ≤ System.Platform.numBits; exact System.Platform.le_numBits
  have hsle : BitVec.sle (0 : BitVec IScalarTy.I64.numBits) i1.bv := by
    rw [BitVec.sle_iff_toInt_le]; show (0:ℤ) ≤ i1.bv.toInt; rw [← hval]; exact h0
  have hsv : i1.bv.toNat = i1.val.toNat := by
    have := BitVec.toNat_toInt_of_sle hsle
    omega
  have hmod : (BitVec.signExtend UScalarTy.Usize.numBits i1.bv).toInt
      = Int.bmod i1.bv.toNat (2 ^ UScalarTy.Usize.numBits) :=
    BitVec.toInt_signExtend_eq_toNat_bmod_of_le hw
  have hbm : Int.bmod (i1.bv.toNat : ℤ) (2 ^ UScalarTy.Usize.numBits) = (i1.val.toNat : ℤ) := by
    rw [hsv]
    have hpos : (0 : ℤ) ≤ (i1.val.toNat : ℤ) := by positivity
    have hbigZ : ((2 ^ 32 : ℕ) : ℤ) ≤ ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ) := by
      exact_mod_cast (show (2:ℕ)^32 ≤ 2 ^ UScalarTy.Usize.numBits by
        apply pow_le_pow_right₀ (by norm_num); show (32:ℕ) ≤ System.Platform.numBits; exact System.Platform.le_numBits)
    have hlt2 : (i1.val.toNat : ℤ) < ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ) := by
      have h32 : (i1.val.toNat : ℤ) < ((2 ^ 32 : ℕ) : ℤ) := by exact_mod_cast (by omega : i1.val.toNat < 2^32)
      omega
    have hemod : (i1.val.toNat : ℤ) % ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ) = (i1.val.toNat : ℤ) :=
      Int.emod_eq_of_lt hpos hlt2
    have hmodlt : (i1.val.toNat : ℤ) % ((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ)
        < (((2 ^ UScalarTy.Usize.numBits : ℕ) : ℤ) + 1) / 2 := by
      rw [hemod]
      have h2 : (i1.val.toNat : ℤ) < ((2 ^ 16 : ℕ) : ℤ) := by exact_mod_cast (by omega : i1.val.toNat < 2^16)
      omega
    rw [Int.bmod_eq_emod_of_lt hmodlt, hemod]
  set r := BitVec.signExtend UScalarTy.Usize.numBits i1.bv with hr
  have hrto : r.toInt = (i1.val.toNat : ℤ) := by rw [hmod, hbm]
  have hrsle : BitVec.sle (0 : BitVec UScalarTy.Usize.numBits) r := by
    rw [BitVec.sle_iff_toInt_le]
    show BitVec.toInt 0 ≤ r.toInt
    rw [hrto]; simp
  have := BitVec.toNat_toInt_of_sle hrsle
  omega

/-- When there is room, `push` succeeds with the appended value. -/
theorem push_eq (ans : alloc.vec.Vec Std.I64) (v : Std.I64)
    (hb : ans.val.length + 1 ≤ U32.max) :
    ∃ W : alloc.vec.Vec Std.I64, W.val = ans.val.concat v ∧ ans.push v = ok W := by
  unfold alloc.vec.Vec.push
  have h : (decide (((ans.val).length + 1 : Nat) ≤ U32.max) ||
      decide (((ans.val).length + 1 : Nat) ≤ Usize.max)) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hb
  rw [dif_pos h]
  exact ⟨_, from_val_eq _ _, rfl⟩

/-- The loop body, one iteration when `i < n` and all bounds hold. -/
theorem body_cont (nums : Slice Std.I64) (n : Std.Usize) (ans : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hi : i < n)
    (hlen : i.val < nums.val.length)
    (h0 : 0 ≤ (nums.val[i.val]!).val)
    (hlt : (nums.val[i.val]!).val < nums.val.length)
    (hlen1000 : nums.val.length ≤ 1000)
    (hpush : ans.val.length + 1 ≤ U32.max)
    (hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ W : alloc.vec.Vec Std.I64, W.val = ans.val.concat (pushVal nums i) ∧
      build_array_loop.body nums n ans i = ok (cont (W, (⟨i.val + 1, hb⟩ : Std.Usize))) := by
  set i1 : IScalar IScalarTy.I64 := nums.val[i.val]! with hi1
  have hi1nat : (i1.val).toNat < nums.val.length := by omega
  have hb16 : i1.val < 2 ^ 16 := by
    have : i1.val < 1000 := by omega
    omega
  have hidxval : (IScalar.hcast (src_ty := IScalarTy.I64) .Usize i1).val = i1.val.toNat :=
    hcast_val i1 h0 hb16
  unfold build_array_loop.body
  rw [if_pos hi]
  rw [index_usize_eq nums i hlen]
  simp only [Std.pure_bind]
  rw [lift_ok]
  simp only [Std.pure_bind]
  rw [index_usize_eq nums (IScalar.hcast (src_ty := IScalarTy.I64) .Usize i1) (by rw [hidxval]; exact hi1nat)]
  simp only [Std.pure_bind]
  set i2 : Std.I64 := nums.val[(IScalar.hcast (src_ty := IScalarTy.I64) .Usize i1).val]! with hi2
  obtain ⟨W, hW, hpush_ok⟩ := push_eq ans i2 hpush
  rw [hpush_ok]
  simp only [Std.pure_bind]
  rw [add_one_ok i hb]
  simp only [Std.pure_bind]
  refine ⟨W, ?_, rfl⟩
  rw [hW]
  congr 1
  show i2 = pushVal nums i
  unfold pushVal
  rw [hi2, hidxval, hi1]
  congr 1
  congr 1
  congr 1
  exact (getElem_eq nums i hlen).symm

/-- The `done` case of the loop body: when `i ≥ n`, the body returns `ans`. -/
theorem body_done (nums : Slice Std.I64) (n : Std.Usize) (ans : alloc.vec.Vec Std.I64)
    (i : Std.Usize) (hi : ¬ i < n) :
    build_array_loop.body nums n ans i = ok (done ans) := by
  unfold build_array_loop.body
  rw [if_neg hi]

/-- Unfolding equation for the Aeneas `loop`. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x => Aeneas.Std.loop body x
            | done x => ok x) := by
  conv_lhs => rw [Aeneas.Std.loop]
  rfl

/-- The full loop characterization by induction on the number of remaining iterations. -/
theorem build_array_loop_eq (nums : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = nums.val.length)
    (hpos : 1 ≤ n.val) (hle : n.val ≤ 1000)
    (hbounds : ∀ k : Nat, k < n.val →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (n.val : Int))
    (ans : alloc.vec.Vec Std.I64) (s : Nat) (hs : s ≤ n.val) (i : Std.Usize)
    (hi : i.val = s) (hlen_ans : ans.val.length ≤ s) :
    ∃ W : alloc.vec.Vec Std.I64,
      W.val = ans.val ++ loopList nums n.val s (n.val - s) ∧
      build_array_loop nums n ans i = ok W := by
  -- induction on m = n.val - s
  obtain ⟨m, hm⟩ : ∃ m, n.val - s = m := ⟨_, rfl⟩
  induction m generalizing s ans i with
  | zero =>
    -- s = n.val, loop terminates immediately
    have hsn : s = n.val := by omega
    refine ⟨ans, ?_, ?_⟩
    · rw [hsn]
      simp [loopList_zero]
    · -- build_array_loop nums n ans i with i.val = s = n.val, not i < n
      have hin : ¬ i < n := by
        have hivn : i.val = n.val := by rw [hi, hsn]
        intro hlt'
        have : i.val < n.val := hlt'
        rw [hivn] at this
        exact lt_irrefl _ this
      unfold build_array_loop
      rw [loop_step]
      simp only
      rw [body_done nums n ans i hin]
      simp
  | succ m ih =>
    -- s < n.val
    have hlt : s < n.val := by omega
    have hiu : i < n := by
      show i.val < n.val
      rw [hi]; exact hlt
    have hlen : i.val < nums.val.length := by
      rw [hi, ← hn]; exact hlt
    have h0 : 0 ≤ (nums.val[i.val]!).val := by
      have := hbounds i.val (by rw [hi]; exact hlt); simpa using this.1
    have hltb : (nums.val[i.val]!).val < nums.val.length := by
      have := hbounds i.val (by rw [hi]; exact hlt)
      rw [← hn]; exact_mod_cast this.2
    have hlen1000 : nums.val.length ≤ 1000 := by rw [← hn]; exact hle
    have hpush : ans.val.length + 1 ≤ U32.max := by
      have h1 : ans.val.length ≤ n.val := by omega
      have h2 : n.val ≤ 1000 := hle
      have hnum : (32 : ℕ) ≤ Aeneas.Std.U32.numBits := by
        simp [Aeneas.Std.U32.numBits]
      have hmax : Aeneas.Std.U32.max = 2 ^ Aeneas.Std.U32.numBits - 1 := by
        simp [Aeneas.Std.U32.max]
      have h3 : (1001 : Nat) ≤ U32.max := by
        rw [hmax]
        have hpow : (2 : Nat) ^ 32 ≤ 2 ^ Aeneas.Std.U32.numBits :=
          Nat.pow_le_pow_right (by norm_num) hnum
        have : (2 : Nat) ^ 32 = 4294967296 := by norm_num
        omega
      omega
    have hb : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hbn : (32 : ℕ) ≤ UScalarTy.Usize.numBits := by
        show (32 : ℕ) ≤ System.Platform.numBits; exact System.Platform.le_numBits
      have hiv : i.val + 1 ≤ n.val := by rw [hi]; omega
      have hs1000 : n.val ≤ 1000 := hle
      have h1000 : (1000 : Nat) < 2 ^ 32 := by norm_num
      calc i.val + 1 ≤ n.val := hiv
        _ ≤ 1000 := hs1000
        _ < 2 ^ 32 := h1000
        _ ≤ 2 ^ UScalarTy.Usize.numBits := by
            apply pow_le_pow_right₀ (by norm_num); exact hbn
    -- apply body_cont
    obtain ⟨W1, hW1, hbody⟩ := body_cont nums n ans i hiu hlen h0 hltb hlen1000 hpush hb
    -- pushVal nums i = pushValNat nums n s
    have hpushval : pushVal nums i = pushValNat nums n s := by
      have hilt : i.val < n.val := by rw [hi]; exact hlt
      unfold pushVal pushValNat
      rw [dif_pos hlt]
      -- LHS: nums.val[(nums.val[i]!).toNat]! ; RHS: nums.val[(nums.val[s]!).toNat]!
      have hbridge : nums.val[i]! = nums.val[s]! := by
        rw [getElem_eq nums i hlen, hi]
      rw [hbridge]
    -- the successor index
    set i1 : Std.Usize := ⟨i.val + 1, hb⟩ with hi1def
    have hi1val : i1.val = s + 1 := by show i.val + 1 = s + 1; rw [hi]
    -- apply IH to W1 with index i1
    have hs1 : s + 1 ≤ n.val := by omega
    have hW1len : W1.val.length = ans.val.length + 1 := by
      rw [hW1]; simp [List.length_concat]
    obtain ⟨W, hWval, hWloop⟩ := ih W1 (s + 1) hs1 i1 hi1val (by omega) (by omega)
    refine ⟨W, ?_, ?_⟩
    · -- W.val = ans.val ++ loopList nums n.val s (n.val - s)
      rw [hWval, hW1]
      rw [hpushval]
      have hmlen : n.val - s = m + 1 := by omega
      have hmlen2 : n.val - (s + 1) = m := by omega
      rw [hmlen, hmlen2]
      rw [List.concat_eq_append, loopList_succ]
      rw [List.append_assoc]
      rfl
    · -- build_array_loop equation
      unfold build_array_loop
      rw [loop_step]
      simp only [hbody, Std.pure_bind]
      exact hWloop

/-- Characterization of `build_array`: the resulting vector's underlying list is
`loopList nums n n 0` where `n = nums.val.length`. -/
theorem build_array_eq (nums : Slice Std.I64)
    (hpos : 1 ≤ nums.val.length) (hle : nums.val.length ≤ 1000)
    (hbounds : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int)) :
    ∀ r : alloc.vec.Vec Std.I64,
      build_array nums = ok r →
        r.val = loopList nums nums.val.length 0 nums.val.length := by
  intro r hr
  unfold build_array at hr
  set n : Std.Usize := Slice.len nums with hndef
  have hnval : n.val = nums.val.length := by rw [hndef, Slice.len_val]
  have hnpos : 1 ≤ n.val := by rw [hnval]; exact hpos
  have hnle : n.val ≤ 1000 := by rw [hnval]; exact hle
  have hnb : ∀ k : Nat, k < n.val →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (n.val : Int) := by
    intro k hk; rw [hnval] at hk; rw [hnval]; exact hbounds k hk
  have hnew : (alloc.vec.Vec.new Std.I64).val = ([] : List Std.I64) := rfl
  obtain ⟨W, hWval, hWloop⟩ :=
    build_array_loop_eq nums n hnval hnpos hnle hnb (alloc.vec.Vec.new Std.I64) 0
      (Nat.zero_le _) (0#usize) rfl (by simp [hnew])
  have hrw : r = W := by
    have h : (ok r : Result (alloc.vec.Vec Std.I64)) = ok W := by
      rw [← hr, hWloop]
    simpa using h
  subst hrw
  rw [hWval, hnew]
  have h0 : n.val - 0 = n.val := by omega
  rw [h0]
  rw [hnval]
  rw [List.nil_append]

/-- Characterization of `loopList` for a permutation: its underlying list, as a
reindexing of `nums.val`. -/
theorem loopList_eq_ofFn (nums : Slice Std.I64)
    (hbounds : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int)) :
    loopList nums nums.val.length 0 nums.val.length
      = List.ofFn (fun j : Fin nums.val.length =>
          nums.val[(nums.val[j.val]!).toNat]!) := by
  unfold loopList
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    congr 1
    unfold pushValNat
    rw [Nat.zero_add]
    have hlen : i < nums.val.length := by
      simpa using h1
    rw [dif_pos hlen]

/-- The reindexing permutation on `Fin n` induced by the permutation `nums`. -/
noncomputable def numsPerm (nums : Slice Std.I64)
    (hbounds : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int))
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val) :
    Equiv.Perm (Fin nums.val.length) :=
  Equiv.ofBijective
    (fun j : Fin nums.val.length =>
      (⟨(nums.val[j.val]!).toNat, by
        have hb := hbounds j.val j.isLt
        have h0 : (0 : ℤ) ≤ (nums.val[j.val]!).val := hb.1
        have hlt : (nums.val[j.val]!).val < (nums.val.length : ℤ) := hb.2
        have htn : ((nums.val[j.val]!).toNat : ℤ) = (nums.val[j.val]!).val :=
          Int.toNat_of_nonneg h0
        have : (nums.val[j.val]!).toNat < nums.val.length := by
          have := hlt
          omega
        exact this⟩ : Fin nums.val.length))
    ((Finite.injective_iff_bijective.mp <| by
      intro a b hab
      have ha := hbounds a.val a.isLt
      have hb := hbounds b.val b.isLt
      have h1 : (0 : ℤ) ≤ (nums.val[a.val]!).val := ha.1
      have h2 : (0 : ℤ) ≤ (nums.val[b.val]!).val := hb.1
      have htoNat : (nums.val[a.val]!).toNat = (nums.val[b.val]!).toNat := by
        have h := congrArg Fin.val hab
        exact h
      have hval : (nums.val[a.val]!).val = (nums.val[b.val]!).val := by
        have ha' : ((nums.val[a.val]!).toNat : ℤ) = (nums.val[a.val]!).val :=
          Int.toNat_of_nonneg h1
        have hb' : ((nums.val[b.val]!).toNat : ℤ) = (nums.val[b.val]!).val :=
          Int.toNat_of_nonneg h2
        rw [← ha', ← hb', htoNat]
      have heq : a.val = b.val := by
        rcases lt_trichotomy a.val b.val with h | h | h
        · exact absurd hval (hinj a.val b.val a.isLt b.isLt h)
        · exact h
        · exact absurd hval.symm (hinj b.val a.val b.isLt a.isLt h)
      exact Fin.ext heq))

/-- The list of pushed values is a permutation of `nums.val`. -/
theorem loopList_perm (nums : Slice Std.I64)
    (hbounds : ∀ k : Nat, k < nums.val.length →
      0 ≤ (nums.val[k]!).val ∧ (nums.val[k]!).val < (nums.val.length : Int))
    (hinj : ∀ i j : Nat, i < nums.val.length → j < nums.val.length → i < j →
      (nums.val[i]!).val ≠ (nums.val[j]!).val) :
    List.Perm (loopList nums nums.val.length 0 nums.val.length) nums.val := by
  rw [loopList_eq_ofFn nums hbounds]
  have hperm := Equiv.Perm.ofFn_comp_perm (numsPerm nums hbounds hinj)
    (fun i : Fin nums.val.length => nums.val[i.val])
  have heq : (fun j : Fin nums.val.length =>
        nums.val[(nums.val[j.val]!).toNat]!)
      = (fun i : Fin nums.val.length => nums.val[i.val])
          ∘ (numsPerm nums hbounds hinj) := by
    funext j
    show nums.val[(nums.val[j.val]!).toNat]! = nums.val[((numsPerm nums hbounds hinj) j).val]
    have hj : ((numsPerm nums hbounds hinj) j).val = (nums.val[j.val]!).toNat := by
      simp only [numsPerm, Equiv.ofBijective_apply]
    simp only [hj]
    have hbd : (nums.val[j.val]!).toNat < nums.val.length := by
      have := hbounds j.val j.isLt
      have htn := Int.toNat_of_nonneg this.1
      omega
    exact List.getElem!_of_getElem? (a := (nums.val[(nums.val[j.val]!).toNat]))
      (List.getElem?_eq_getElem hbd)
  rw [heq]
  exact hperm.trans (by rw [List.ofFn_getElem])

end Aegis.BuildArray

end -- Aegis.BuildArray.BuildArrayLoop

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
    sorry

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
    intro r hr v
    have hrval : r.val = Aegis.BuildArray.loopList nums nums.val.length 0 nums.val.length :=
      Aegis.BuildArray.build_array_eq nums hnums_pos hnums_le hnums_bounds r hr
    have hperm := Aegis.BuildArray.loopList_perm nums hnums_bounds hnums_inj
    unfold countOcc
    rw [hrval]
    exact hperm.countP_eq _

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
