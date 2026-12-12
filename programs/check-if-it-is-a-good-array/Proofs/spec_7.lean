import Aegis.IsGoodArray.Code.Funs

/-
Proof of `spec_7` (check-if-it-is-a-good-array).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.IsGoodArray.GcdAux

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.IsGoodArray.GcdAux

/-- One-step unfolding of the Aeneas structured loop. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (body x >>= fun r => match r with
        | cont x => Aeneas.Std.loop body x
        | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl



/-- Total Euclidean gcd on integers, matching `gcd_i64` exactly (raw value). -/
def igcd (a b : Int) : Int :=
  if b = 0 then a
  else igcd b (a.tmod b)
termination_by Int.natAbs b
decreasing_by
  have h : (a.tmod b).natAbs = a.natAbs % b.natAbs := Int.natAbs_tmod a b
  have hb : b.natAbs ≠ 0 := by simpa using (by assumption : b ≠ 0)
  have hlt : a.natAbs % b.natAbs < b.natAbs := Nat.mod_lt _ (by omega)
  omega

/-- When the divisor is nonzero, the I64 mod operation returns the signed
remainder of the underlying integer values. -/
theorem mod_spec (a b : Std.I64) (hb : b != 0#i64) :
    a % b = ok ⟨(a.bv.srem b.bv : BitVec _)⟩
      ∧ ((⟨a.bv.srem b.bv⟩ : Std.I64).val) = a.val.tmod b.val := by
  have hbval : b.val ≠ 0 := by
    intro h
    have hb0 : b = 0#i64 := by
      cases b with
      | mk bv =>
        apply congrArg
        rw [← BitVec.toInt_inj]; exact h
    rw [hb0] at hb; simp at hb
  constructor
  · rw [instHModIScalarResult]
    show @Aeneas.Std.IScalar.rem _ a b = _
    unfold Aeneas.Std.IScalar.rem
    split
    · rename_i hc
      congr 1
    · rename_i hc
      exact absurd (by simpa using hc) hbval
  · show (a.bv.srem b.bv).toInt = a.val.tmod b.val
    rw [BitVec.toInt_srem]
    rfl

theorem i64_eq_mk (a : Std.I64) : a = ⟨a.val⟩ := by
  cases a with
  | mk bv =>
    apply congrArg
    rw [← BitVec.toInt_inj]
    simp

theorem gcd_i64_spec (a b : Std.I64) :
    Aegis.IsGoodArray.gcd_i64 a b = ok ⟨igcd a.val b.val⟩ := by
  induction hn : b.val.natAbs using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  show Aeneas.Std.loop
      (fun (x : Std.I64 × Std.I64) => match x with
        | (a1, b1) => Aegis.IsGoodArray.gcd_i64_loop.body a1 b1) (a, b) = _
  rw [loop_unfold (fun (x : Std.I64 × Std.I64) => match x with
        | (a1, b1) => Aegis.IsGoodArray.gcd_i64_loop.body a1 b1) (a, b)]
  unfold Aegis.IsGoodArray.gcd_i64_loop.body
  dsimp only
  split
  · rename_i hb
    -- b ≠ 0 : recursive case
    have hbne : b ≠ 0#i64 := by
      intro h; rw [h] at hb; simp at hb
    -- generalize the result of the mod operation
    have hmod := mod_spec a b hb
    set c : Std.I64 := ⟨(a.bv.srem b.bv : BitVec _)⟩ with hc_def
    have hc_mod : a % b = ok c := hmod.1
    have hc_val : c.val = a.val.tmod b.val := hmod.2
    rw [hc_mod]
    conv_lhs =>
      rw [show (do let r ← ok c; ok (cont (b, r)))
            = ok ((cont (b, c)) : ControlFlow (I64 × I64) Std.I64) from
            bind_tc_ok c (fun r => ok (cont (b, r)))]
    rw [bind_tc_ok]
    have hbval_ne0 : b.val ≠ 0 := by
      intro h
      apply hbne
      cases b with
      | mk bv =>
        apply congrArg
        rw [← BitVec.toInt_inj]
        exact h
    have hbpos : b.val.natAbs ≠ 0 := by
      simpa using hbval_ne0
    have hmeasure : c.val.natAbs < n := by
      rw [hc_val]
      have h : (a.val.tmod b.val).natAbs = a.val.natAbs % b.val.natAbs :=
        Int.natAbs_tmod a.val b.val
      rw [h]
      have hlt : a.val.natAbs % b.val.natAbs < b.val.natAbs :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hbpos)
      omega
    have hkey := ih c.val.natAbs hmeasure b c rfl
    show Aegis.IsGoodArray.gcd_i64 b c = _
    rw [hkey]
    have hbval_ne : b.val ≠ 0 := by
      intro h; apply hbpos; omega
    have hgcd : igcd b.val c.val = igcd a.val b.val := by
      rw [hc_val]
      conv_rhs => unfold igcd; rw [if_neg hbval_ne]
    congr 1
    exact congrArg (fun z : Int => (⟨z⟩ : Std.I64)) hgcd
  · rename_i hb
    -- b = 0 : base case
    have hb0 : b = 0#i64 := by
      by_contra hne
      apply hb
      simp [hne]
    have hval : igcd a.val b.val = a.val := by
      rw [hb0]; simp [igcd]
    rw [show igcd a.val b.val = a.val from hval]
    rw [bind_tc_ok]
    show ok a = ok ⟨a.val⟩
    congr 1
    exact i64_eq_mk a

/-- `igcd` on nonnegative inputs equals the natural-number gcd of the
absolute values. -/
theorem igcd_eq_nmgcd (n : Nat) : ∀ a b : Int, b.natAbs = n → 0 ≤ a → 0 ≤ b →
    igcd a b = (Nat.gcd a.natAbs b.natAbs : Int) := by
  induction n using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hb ha hb0
  unfold igcd
  split
  · rename_i hb0'
    rw [hb0']
    show a = (Nat.gcd a.natAbs (0:Int).natAbs : Int)
    simp [Int.natAbs_of_nonneg ha]
  · rename_i hb0'
    have hbne : b ≠ 0 := hb0'
    have hatmod_nonneg : 0 ≤ a.tmod b := Int.tmod_nonneg b ha
    have hlt : (a.tmod b).natAbs < m := by
      rw [← hb]
      have h : (a.tmod b).natAbs = a.natAbs % b.natAbs := Int.natAbs_tmod a b
      rw [h]
      have hbpos : 0 < b.natAbs := by rw [Int.natAbs_pos]; exact hbne
      exact Nat.mod_lt _ hbpos
    have hrec := ih (a.tmod b).natAbs hlt b (a.tmod b) rfl hb0 hatmod_nonneg
    rw [hrec]
    rw [Int.natAbs_tmod a b]
    rw [Nat.gcd_comm b.natAbs (a.natAbs % b.natAbs)]
    rw [Nat.gcd_comm a.natAbs b.natAbs, Nat.gcd_rec b.natAbs a.natAbs]

/-- `igcd` is commutative on nonnegative inputs. -/
theorem igcd_comm_eq (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    igcd a b = igcd b a := by
  rw [igcd_eq_nmgcd b.natAbs a b rfl ha hb,
      igcd_eq_nmgcd a.natAbs b a rfl hb ha, Nat.gcd_comm]

/-- `igcd 1 x = 1` for any nonnegative `x`. -/
theorem igcd_one_left (x : Int) (hx : 0 ≤ x) : igcd 1 x = 1 := by
  rw [igcd_eq_nmgcd x.natAbs 1 x rfl (by norm_num) hx]
  simp

/-- Fold of `igcd` over a list, starting from an accumulator. -/
def accGcd (g : Int) (l : List Int) : Int := l.foldl igcd g

theorem accGcd_cons (g : Int) (v : Int) (l : List Int) :
    accGcd g (v :: l) = accGcd (igcd g v) l := by
  simp [accGcd, List.foldl]

theorem accGcd_one (l : List Int) (hl : ∀ x ∈ l, 0 ≤ x) :
    accGcd 1 l = 1 := by
  induction l with
  | nil => simp [accGcd]
  | cons x xs ih =>
    rw [accGcd_cons]
    have hx : (0:Int) ≤ x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hl y (by simp [hy])
    rw [igcd_one_left x hx, ih hxs]

/-- `igcd` of two nonnegative integers is nonnegative. -/
theorem igcd_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ igcd a b := by
  rw [igcd_eq_nmgcd b.natAbs a b rfl ha hb]; exact Int.natCast_nonneg _

/-- The accumulator stays nonnegative along a fold over a nonnegative list. -/
theorem accGcd_nonneg (g : Int) (l : List Int) (hg : 0 ≤ g)
    (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ accGcd g l := by
  induction l generalizing g with
  | nil => exact hg
  | cons x xs ih =>
    rw [accGcd_cons]
    exact ih (igcd g x) (igcd_nonneg g x hg (hl x (by simp)))
      (fun y hy => hl y (by simp [hy]))

/-- Commutativity condition for folding, on nonnegative inputs. -/
theorem igcd_fold_comm (z x y : Int) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    igcd (igcd z x) y = igcd (igcd z y) x := by
  have e1 : igcd (igcd z x) y = (Nat.gcd (Nat.gcd z.natAbs x.natAbs) y.natAbs : Int) := by
    rw [igcd_eq_nmgcd y.natAbs (igcd z x) y rfl (igcd_nonneg z x hz hx) hy,
        igcd_eq_nmgcd x.natAbs z x rfl hz hx]
    simp [Int.natAbs_natCast]
  have e2 : igcd (igcd z y) x = (Nat.gcd z.natAbs (Nat.gcd y.natAbs x.natAbs) : Int) := by
    rw [igcd_eq_nmgcd x.natAbs (igcd z y) x rfl (igcd_nonneg z y hz hy) hx,
        igcd_eq_nmgcd y.natAbs z y rfl hz hy]
    simp only [Int.natAbs_natCast, Nat.gcd_assoc]
  rw [e1, e2, Nat.gcd_comm y.natAbs x.natAbs]
  exact_mod_cast Nat.gcd_assoc z.natAbs x.natAbs y.natAbs

/-- Fold of `igcd` over permuted nonnegative lists agrees, with a nonnegative
accumulator. -/
theorem accGcd_perm {l₁ l₂ : List Int} (h : List.Perm l₁ l₂) :
    ∀ (g : Int), 0 ≤ g →
      ∀ (hl₁ : ∀ x ∈ l₁, 0 ≤ x) (hl₂ : ∀ x ∈ l₂, 0 ≤ x),
        accGcd g l₁ = accGcd g l₂ := by
  induction h with
  | nil => intro g _ _ _; rfl
  | @cons a l₃ l₄ hp ih =>
    intro g hg hl₁ hl₂
    have hl₃ : ∀ x ∈ l₃, 0 ≤ x := fun x hx => hl₁ x (by simp [hx])
    have hl₄ : ∀ x ∈ l₄, 0 ≤ x := fun x hx => hl₂ x (by simp [hx])
    have ha : (0:Int) ≤ igcd g a := igcd_nonneg g a hg (hl₁ a (by simp))
    exact ih (igcd g a) ha hl₃ hl₄
  | @swap a b l =>
    intro g hg hl₁ hl₂
    simp only [accGcd, List.foldl_cons]
    rw [igcd_fold_comm g a b hg (hl₁ a (by simp)) (hl₁ b (by simp))]
  | @trans l₁ l₃ l₂ p q ih₁ ih₂ =>
    intro g hg hl₁ hl₂
    have hl₃ : ∀ x ∈ l₃, 0 ≤ x := fun x hx => hl₁ x (p.mem_iff.mpr hx)
    exact (ih₁ g hg hl₁ hl₃).trans (ih₂ g hg hl₃ hl₂)

/-- Value of the `Std.Usize` one. -/
theorem usize_one_val : (1#usize : Std.Usize).val = 1 := rfl

/-- The raw value of the `Std.Usize` built from a `Nat` below the word size. -/
theorem uscalar_val_mk (n : Nat) (h : n < 2 ^ System.Platform.numBits) :
    ((⟨n⟩ : Std.Usize)).val = n := by
  show (Nat.cast n : BitVec _).toNat = n
  rw [BitVec.natCast_eq_ofNat, BitVec.toNat_eq_nat]
  exact ⟨h, rfl⟩

/-- `tryMk` on `Usize` reduces to `ok` when there is no overflow. -/
theorem tryMk_val_reduce (x : Nat) (h : x < 2 ^ System.Platform.numBits) :
    (Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize x : Result Std.Usize) =
      ok ⟨⟨x, h⟩⟩ := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt Aeneas.Std.UScalar.check_bounds
  have hx : x < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits := h
  have hb : decide (x < 2 ^ (Aeneas.Std.UScalarTy.Usize).numBits) = true := by
    simp only [decide_eq_true_eq]; exact hx
  simp only [hb, dif_pos, Result.ofOption]
  rfl

/-- `i < Slice.len nums` iff `i.val < nums.val.length`. -/
theorem lt_slice_len (nums : Slice Std.I64) (i : Std.Usize) :
    i < Slice.len nums ↔ i.val < nums.val.length := by
  rw [UScalar.lt_equiv]
  rfl

/-- Adding `1` to a `Usize` index (in the Result scalar arithmetic) reduces to
    `ok ⟨i.val + 1⟩` when there is no overflow. -/
theorem UScalar_add_one_reduce (i : Std.Usize) (hbound : i.val + 1 < 2 ^ System.Platform.numBits) :
    (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1⟩ : Std.Usize) := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add
  rw [tryMk_val_reduce (i.val + (1#usize : Std.Usize).val) (by simpa using hbound)]
  congr 1
  apply UScalar.val_eq_imp_iff.mpr
  show i.val + (1#usize : Std.Usize).val = ((↑↑i + 1 : BitVec (System.Platform.numBits))).toNat
  have hw : (1:Nat) < 2^System.Platform.numBits :=
    Nat.one_lt_two_pow (by have h := System.Platform.le_numBits; omega)
  have h1 : (1 : BitVec (System.Platform.numBits)).toNat = 1 := by
    rw [show (1:BitVec (System.Platform.numBits)) = BitVec.ofNat _ 1 from rfl,
        BitVec.toNat_eq_nat]
    exact ⟨hw, rfl⟩
  have h2 : ((↑↑i : BitVec (System.Platform.numBits))).toNat = i.val := by simp
  have hlt : (↑↑i : BitVec (System.Platform.numBits)).toNat
      + (1 : BitVec (System.Platform.numBits)).toNat < 2 ^ System.Platform.numBits := by
    rw [h1, h2]; exact hbound
  rw [BitVec.toNat_add_of_lt hlt, h1, h2]
  rfl

/-- Characterization of `index_usize` on a valid index. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    Slice.index_usize nums i = ok nums[i] := by
  unfold Slice.index_usize
  have hpos : nums[i]? = some nums[i] := by
    show (nums.val : List Std.I64)[i.val]?
        = some ((nums.val : List Std.I64)[i.val])
    exact List.getElem?_eq_getElem h
  rw [hpos]

/-- Value of a slice element equals the corresponding list element. -/
theorem getElem_val_eq (nums : Slice Std.I64) (i : Std.Usize) (h : i.val < nums.val.length) :
    ((nums[i]).val : Int) = (nums.val.map (fun x => x.val))[i.val]'(by simpa using h) := by
  exact List.getElem_map_rev IScalar.val

/-- The raw value of `⟨n⟩ : Std.I64` is the `BitVec.ofInt` integer value. -/
theorem i64_val_mk (n : Int) :
    ((⟨n⟩ : Std.I64)).val = (BitVec.ofInt 64 n).toInt := by
  have hbv : ((⟨n⟩ : Std.I64)).bv = BitVec.ofInt 64 n := IScalar.bv_mk_apply n
  show ((⟨n⟩ : Std.I64)).bv.toInt = _
  rw [hbv]

/-- For a nonnegative 63-bit integer, the raw value of `⟨n⟩ : Std.I64` is `n`. -/
theorem i64_val_mk_nonneg (n : Int) (hn : 0 ≤ n) (hlt : n < 2 ^ 63) :
    ((⟨n⟩ : Std.I64)).val = n := by
  rw [i64_val_mk, BitVec.toInt_ofInt_eq_self (by norm_num) (by omega) (by omega)]

/-- For a nonnegative 63-bit integer, `⟨n⟩ = 1#i64` iff `n = 1`. -/
theorem i64_mk_eq_one_iff (n : Int) (hn : 0 ≤ n) (hlt : n < 2 ^ 63) :
    ((⟨n⟩ : Std.I64) = 1#i64) ↔ n = 1 := by
  constructor
  · intro h
    have hv := congrArg (·.val) h
    rw [i64_val_mk_nonneg n hn hlt] at hv
    have h1 : ((1#i64 : Std.I64)).val = 1 := by decide
    rw [h1] at hv
    exact hv
  · intro h
    subst h
    exact I64.bv_eq_imp_eq_iff.mpr rfl

/-- The gcd of two nonnegative integers bounded by a common bound is itself
bounded by that bound. -/
theorem igcd_bound (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (B : Int)
    (haB : a ≤ B) (hbB : b ≤ B) (hB : 0 ≤ B) : 0 ≤ igcd a b ∧ igcd a b ≤ B := by
  rw [igcd_eq_nmgcd b.natAbs a b rfl ha hb]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  have hle : Nat.gcd a.natAbs b.natAbs ≤ B.natAbs := by
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · -- a = 0
      have : a.natAbs = 0 := by omega
      rw [this, Nat.gcd_zero_left]
      omega
    · have h1 : Nat.gcd a.natAbs b.natAbs ≤ a.natAbs :=
        Nat.gcd_le_left _ (by omega)
      omega
  have : (Nat.gcd a.natAbs b.natAbs : Int) ≤ (B.natAbs : Int) := by exact_mod_cast hle
  rwa [Int.natAbs_of_nonneg hB] at this

/-- Characterization of `is_good_array_loop` in terms of `accGcd`. -/
theorem is_good_array_loop_char (nums : Slice Std.I64)
    (hnn : ∀ v ∈ (nums.val.map (fun x => x.val)), 0 ≤ v)
    (hle : ∀ w ∈ (nums.val.map (fun x => x.val)), w ≤ 1000000000)
    (hlen_max : nums.val.length ≤ 100000) :
    ∀ (n : Nat) (g : Std.I64) (i : Std.Usize),
      i.val + n = nums.val.length → 0 ≤ g.val → g.val ≤ 1000000000 →
      is_good_array_loop nums g i =
        ok (decide (accGcd g.val ((nums.val.map (fun x => x.val)).drop i.val) = 1)) := by
  intro n
  induction n with
  | zero =>
    intro g i h _ _
    -- i.val = length, so i < len is false
    have hlen : i.val = nums.val.length := by omega
    rw [is_good_array_loop, loop_unfold]
    dsimp only
    unfold is_good_array_loop.body
    dsimp only
    have hlt : ¬ (i < Slice.len nums) := by
      rw [lt_slice_len]; omega
    rw [if_neg hlt]
    -- else branch: ok (done (decide (g = 1)))
    have hdrop : (nums.val.map (fun x => x.val)).drop i.val = [] := by
      rw [hlen]; simp
    rw [hdrop]
    rw [bind_tc_ok]
    show ok (decide (g = 1#i64)) = ok (decide (accGcd g.val ([] : List Int) = 1))
    simp only [accGcd, List.foldl_nil]
    have hiff : (g = 1#i64) ↔ (g.val = 1) := by
      constructor
      · intro hg; rw [hg]; rfl
      · intro hv
        have : g = (⟨g.val⟩ : Std.I64) := i64_eq_mk g
        rw [this, hv]; rfl
    congr 1
    simp only [hiff]
    rfl
  | succ n ih =>
    intro g i h hg_lb hg_ub
    have hlt : i.val < nums.val.length := by omega
    rw [is_good_array_loop, loop_unfold]
    dsimp only
    unfold is_good_array_loop.body
    dsimp only
    rw [if_pos (lt_slice_len nums i |>.mpr hlt)]
    -- reduce the bind chain
    simp only [index_usize_eq nums i hlt, bind_ok, gcd_i64_spec]
    -- abbreviations
    set v : Int := ((nums[i]).val : Int) with hv_def
    have hvval : v = (nums.val.map (fun x => x.val))[i.val]'(by simpa using hlt) :=
      getElem_val_eq nums i hlt
    -- drop i = v :: drop (i+1)
    have hlt' : i.val < (nums.val.map (fun x => x.val)).length := by simp [hlt]
    have hdcons : (nums.val.map (fun x => x.val)).drop i.val
        = v :: (nums.val.map (fun x => x.val)).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt', hvval]
    -- the successor index reduces to ok (i.val + 1)
    have hbound : i.val + 1 < 2 ^ System.Platform.numBits := by
      have h32 : (32 : Nat) ≤ System.Platform.numBits := System.Platform.le_numBits
      have : (100000 : Nat) < 2 ^ 32 := by norm_num
      have hl : i.val < 100000 := lt_of_lt_of_le hlt (by omega)
      calc i.val + 1 ≤ 100000 := by omega
        _ < 2 ^ 32 := this
        _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) h32
    have hidx : (i + 1#usize : Result Std.Usize) = ok (⟨i.val + 1⟩ : Std.Usize) :=
      UScalar_add_one_reduce i hbound
    -- nonnegativity and bound of v
    have hv_mem : v ∈ (nums.val.map (fun x => x.val)) := by
      rw [hvval]
      exact List.getElem_mem _
    have hv_nn : 0 ≤ v := hnn v hv_mem
    have hv_ub : v ≤ 1000000000 := hle v hv_mem
    -- nonnegativity and bound of the new accumulator gcd
    have hgcd_nn : 0 ≤ igcd g.val v := igcd_nonneg g.val v hg_lb hv_nn
    have hgcd_ub : igcd g.val v ≤ 1000000000 := by
      have := igcd_bound g.val v hg_lb hv_nn 1000000000 hg_ub hv_ub (by norm_num)
      exact this.2
    have hgcd_lt : igcd g.val v < 2 ^ 63 := by
      have : (1000000000 : Int) < 2 ^ 63 := by norm_num
      omega
    rw [hdcons, accGcd_cons]
    -- split on whether the gcd condition holds
    rcases eq_or_ne (igcd g.val v) 1 with hc | hc
    · -- gcd reached 1
      have hP : ((⟨igcd g.val v⟩ : Std.I64) = 1#i64) :=
        (i64_mk_eq_one_iff (igcd g.val v) hgcd_nn hgcd_lt).mpr hc
      rw [if_pos hP]
      rw [bind_tc_ok]
      have hlist_nn : ∀ x ∈ ((nums.val.map (fun x => x.val)).drop (i.val + 1) : List Int),
          (0:Int) ≤ x := by
        intro x hx
        exact hnn x (List.mem_of_mem_drop hx)
      have hval1 : accGcd (igcd g.val v)
          ((nums.val.map (fun x => x.val)).drop (i.val + 1) : List Int) = 1 := by
        rw [hc]; exact accGcd_one _ hlist_nn
      rw [hval1]
      rfl
    · -- continue the loop
      have hnP : ¬ ((⟨igcd g.val v⟩ : Std.I64) = 1#i64) := by
        intro h
        exact hc ((i64_mk_eq_one_iff (igcd g.val v) hgcd_nn hgcd_lt).mp h)
      rw [if_neg hnP]
      rw [hidx]
      simp only [bind_ok]
      have hgval : ((⟨igcd g.val v⟩ : Std.I64)).val = igcd g.val v :=
        i64_val_mk_nonneg (igcd g.val v) hgcd_nn hgcd_lt
      have hidxval : ((⟨i.val + 1⟩ : Std.Usize)).val = i.val + 1 := by
        show ((↑↑i + 1 : BitVec (System.Platform.numBits))).toNat = i.val + 1
        have hw : (1:Nat) < 2^System.Platform.numBits :=
          Nat.one_lt_two_pow (by have h := System.Platform.le_numBits; omega)
        have h1 : (1 : BitVec (System.Platform.numBits)).toNat = 1 := by
          rw [show (1:BitVec (System.Platform.numBits)) = BitVec.ofNat _ 1 from rfl,
              BitVec.toNat_eq_nat]
          exact ⟨hw, rfl⟩
        have h2 : ((↑↑i : BitVec (System.Platform.numBits))).toNat = i.val := by simp
        have hlt : (↑↑i : BitVec (System.Platform.numBits)).toNat
            + (1 : BitVec (System.Platform.numBits)).toNat < 2 ^ System.Platform.numBits := by
          rw [h1, h2]; exact hbound
        rw [BitVec.toNat_add_of_lt hlt, h1, h2]
      have hlen2 : ((⟨i.val + 1⟩ : Std.Usize)).val + n = nums.val.length := by
        rw [hidxval]; omega
      have hih := ih (⟨igcd g.val v⟩ : Std.I64) ⟨i.val + 1⟩ hlen2
        (by rw [hgval]; exact hgcd_nn) (by rw [hgval]; exact hgcd_ub)
      rw [hgval, hidxval] at hih
      simp only [bind_tc_ok]
      convert hih using 2
      congr 1
      funext x
      dsimp only [is_good_array_loop.body]
      simp only [gcd_i64_spec, bind_ok]

/-- `igcd 0 x = x`. -/
theorem igcd_zero_left (x : Int) : igcd 0 x = x := by
  unfold igcd
  by_cases hx : x = 0
  · subst hx; rfl
  · have hz : (0 : Int).tmod x = 0 := by
      rw [Int.tmod_def]; simp
    show (if x = 0 then 0 else igcd x ((0:Int).tmod x)) = x
    rw [if_neg hx, hz]
    show igcd x 0 = x
    unfold igcd
    rfl

/-- Characterization of `is_good_array` when the array is nonempty. -/
theorem is_good_array_char (nums : Slice Std.I64)
    (hnn : ∀ v ∈ (nums.val.map (fun x => x.val)), 0 ≤ v)
    (hle : ∀ w ∈ (nums.val.map (fun x => x.val)), w ≤ 1000000000)
    (hlen_max : nums.val.length ≤ 100000)
    (hlen : 1 ≤ nums.val.length) :
    is_good_array nums =
      ok (decide (accGcd 0 (nums.val.map (fun x => x.val)) = 1)) := by
  unfold is_good_array
  have hpos : (0#usize : Std.Usize) < Slice.len nums := by
    rw [lt_slice_len]
    show (0 : Nat) < nums.val.length
    omega
  have hne : (Slice.len nums) ≠ 0#usize := by
    intro h; rw [h] at hpos; exact lt_irrefl _ hpos
  rw [if_neg hne]
  -- reduce the index_usize at 0
  have h0 : (0 : Nat) < nums.val.length := by omega
  have hidx0lt : (0#usize : Std.Usize).val < nums.val.length := by
    show (0 : Nat) < nums.val.length
    omega
  have hidx0 : Slice.index_usize nums 0#usize = ok nums[0] :=
    index_usize_eq nums 0#usize hidx0lt
  rw [hidx0, bind_ok]
  -- apply the loop characterization at n = length - 1, i = 1#usize
  have hval : ((nums[0]).val : Int) = (nums.val.map (fun x => x.val))[0]'(by rw [List.length_map]; exact h0) :=
    List.getElem_map_rev IScalar.val
  have hlen_eq : (1#usize : Std.Usize).val + (nums.val.length - 1) = nums.val.length := by
    show (1 : Nat) + (nums.val.length - 1) = nums.val.length
    omega
  have hidx0map : (0 : Nat) < (nums.val.map (fun x => x.val)).length := by
    rw [List.length_map]; exact h0
  have hg_nn : 0 ≤ (nums[0]).val := by
    have := hnn (nums[0]).val (by
      rw [hval]; exact List.getElem_mem hidx0map)
    exact this
  have hg_ub : (nums[0]).val ≤ 1000000000 := by
    have := hle (nums[0]).val (by
      rw [hval]; exact List.getElem_mem hidx0map)
    exact this
  have hloop := is_good_array_loop_char nums hnn hle hlen_max
    (nums.val.length - 1) (nums[0]) (1#usize) hlen_eq hg_nn hg_ub
  rw [hloop]
  -- now relate accGcd (nums[0].val) (drop 1) to accGcd 0 (full list)
  congr 1
  -- reduce the index `↑1#usize` to `1`
  have h1idx : ((1#usize : Std.Usize)).val = 1 := rfl
  rw [h1idx]
  -- full list = (first elem) :: drop 1
  have hdcons : (nums.val.map (fun x => x.val))
      = (nums.val.map (fun x => x.val))[0]'hidx0map
        :: (nums.val.map (fun x => x.val)).drop 1 := by
    have h := List.getElem_cons_drop hidx0map
    rw [List.drop_zero] at h
    exact h.symm
  -- compute accGcd 0 (full) = accGcd (first) (drop 1)
  have hkey : accGcd 0 (nums.val.map (fun x => x.val))
      = accGcd ((nums[0]).val) ((nums.val.map (fun x => x.val)).drop 1) := by
    conv_lhs => rw [hdcons]
    rw [accGcd_cons, igcd_zero_left, hval]
  rw [hkey]

/-- Injectivity of the `ok` constructor on the Aeneas `Result`. -/
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  exact ok.injEq ▸ h

end Aegis.IsGoodArray.GcdAux

end -- Aegis.IsGoodArray.GcdAux

/-!
# Specifications of `Aegis.IsGoodArray.is_good_array`

LeetCode problem `check-if-it-is-a-good-array`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
  open Aegis.IsGoodArray (is_good_array)
  open Aegis.IsGoodArray.GcdAux (accGcd)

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
    -- nonnegativity and bounds for contents nums
    have hnn_nums : ∀ v ∈ contents nums, 0 ≤ v := by
      intro v hv; obtain ⟨h1, _⟩ := hrange v hv; omega
    have hle_nums : ∀ w ∈ contents nums, w ≤ 1000000000 := by
      intro w hw; obtain ⟨_, h2⟩ := hrange w hw; omega
    -- the permutation relation between contents ys and contents nums
    have hperm : List.Perm (contents nums) (contents ys) := by
      set N := (contents nums).length with hN
      -- the bijection on Fin N induced by p
      set toFun : Fin N → Fin N := fun i => ⟨p i.val, hp_lt i.val i.isLt⟩ with htoFun
      have hinj : Function.Injective toFun := by
        intro i j hij
        have hval : p i.val = p j.val := congrArg Fin.val hij
        have : i.val = j.val := hp_inj i.val j.val i.isLt j.isLt hval
        exact Fin.ext this
      have hbij : Function.Bijective toFun :=
        (Finite.injective_iff_bijective).mp hinj
      set σ : Equiv.Perm (Fin N) := Equiv.ofBijective toFun hbij with hσ
      -- f i = contents nums at i
      set f : Fin N → Int := fun i => (contents nums)[i.val] with hf
      -- the key rewrites
      have hofFn_nums : List.ofFn f = contents nums := List.ofFn_getElem
      have hofFn_ys : List.ofFn (f ∘ σ) = contents ys := by
        apply List.ext_getElem
        · rw [List.length_ofFn, hys_len]
        · intro k h1 h2
          -- LHS: (contents ys)[k], RHS: (ofFn (f∘σ))[k] = f (σ ⟨k,_⟩) = contents nums (p k)
          have hkN : k < N := by
            have : (List.ofFn (f ∘ σ)).length = N := by rw [List.length_ofFn]
            rw [this] at h1; exact h1
          have hlen_ys : k < (contents ys).length := by rw [hys_len]; exact hkN
          rw [List.getElem_ofFn]
          show f (σ ⟨k, hkN⟩) = (contents ys)[k]'hlen_ys
          -- f (σ ⟨k,hkN⟩) = contents nums (p k)
          have hfs : f (σ ⟨k, hkN⟩) = (contents nums)[p k]'(hp_lt k hkN) := rfl
          rw [hfs]
          -- bridge from nth (getD) to getElem
          have hky : k < (contents nums).length := hkN
          have hgetD : nth (contents ys) k = nth (contents nums) (p k) := hys k hky
          unfold nth at hgetD
          rw [List.getD_eq_getElem _ _ hlen_ys, List.getD_eq_getElem _ _ (hp_lt k hkN)] at hgetD
          exact hgetD.symm
      -- assemble the permutation
      have hperm' := Equiv.Perm.ofFn_comp_perm σ f
      rw [hofFn_nums, hofFn_ys] at hperm'
      exact hperm'.symm
    -- derive nonnegativity and bounds for contents ys from the permutation
    have hnn_ys : ∀ v ∈ contents ys, 0 ≤ v := fun v hv => hnn_nums v (hperm.mem_iff.mpr hv)
    have hle_ys : ∀ w ∈ contents ys, w ≤ 1000000000 := fun w hw => hle_nums w (hperm.mem_iff.mpr hw)
    -- characterize both arrays
    have hlen_nums_eq : (contents nums).length = nums.val.length := by
      simp [contents]
    have hlen_ys_eq : (contents ys).length = ys.val.length := by
      simp [contents]
    have hchar_nums : is_good_array nums
        = ok (decide (accGcd 0 (contents nums) = 1)) :=
      Aegis.IsGoodArray.GcdAux.is_good_array_char nums
        (fun v hv => hnn_nums v hv) (fun w hw => hle_nums w hw)
        (by rw [← hlen_nums_eq]; exact hlen_max) (by rw [← hlen_nums_eq]; exact hlen)
    have hchar_ys : is_good_array ys
        = ok (decide (accGcd 0 (contents ys) = 1)) :=
      Aegis.IsGoodArray.GcdAux.is_good_array_char ys
        (fun v hv => hnn_ys v hv) (fun w hw => hle_ys w hw)
        (by rw [← hlen_ys_eq, hys_len]; exact hlen_max)
        (by rw [← hlen_ys_eq, hys_len]; exact hlen)
    -- the two gcd accumulators agree
    have hgcd_eq : accGcd 0 (contents nums) = accGcd 0 (contents ys) :=
      Aegis.IsGoodArray.GcdAux.accGcd_perm hperm 0 (by norm_num) hnn_nums hnn_ys
    -- assemble
    intro r r' hr hr'
    rw [hchar_nums] at hr
    rw [hchar_ys] at hr'
    have hr_eq : decide (accGcd 0 (contents nums) = 1) = r :=
      Aegis.IsGoodArray.GcdAux.ok_inj hr
    have hr'_eq : decide (accGcd 0 (contents ys) = 1) = r' :=
      Aegis.IsGoodArray.GcdAux.ok_inj hr'
    have hdec : decide (accGcd 0 (contents nums) = 1) = decide (accGcd 0 (contents ys) = 1) := by
      rw [hgcd_eq]
    rw [← hr_eq, ← hr'_eq]; exact hdec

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
