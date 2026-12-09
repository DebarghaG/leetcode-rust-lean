import Aegis.XorGame.Code.Funs

/-
Proof of `spec_1` (chalkboard-xor-game).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.XorGame.Code.Correctness

/-!
Helper lemmas for the correctness of `Aegis.XorGame.xor_game`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.XorGame

/-- Modulo by two on `Std.Usize` never fails: it returns the underlying nat value. -/
theorem usize_mod_two (i : Std.Usize) (h : i.val % 2 < 2 ^ UScalarTy.Usize.numBits) :
    (i % 2#usize : Result Std.Usize) = ok (UScalar.ofNatCore (i.val % 2) h) := by
  unfold Aeneas.Std.instHModUScalarResult
  rfl

/-- Unfolding equation for the generic `loop`. -/
theorem loop_unfold {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (do let r ← body x
          match r with
            | cont x => loop body x
            | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

theorem len_val (nums : Slice Std.I64) : (Slice.len nums).val = nums.val.length := rfl

theorem slice_getElem?_u (nums : Slice Std.I64) (i : Std.Usize) (h : i.val < nums.val.length) :
    nums[i]? = some (nums.val[i.val]) := List.getElem?_eq_getElem h

theorem index_usize_lt {nums : Slice Std.I64} {i : Std.Usize} (h : i.val < nums.val.length) :
    Slice.index_usize nums i = ok (nums.val[i.val]) := by
  unfold Aeneas.Std.Slice.index_usize
  rw [slice_getElem?_u nums i h]

theorem tryMk_lt {ty : UScalarTy} {x : ℕ} (h : x < 2 ^ ty.numBits) :
    Aeneas.Std.UScalar.tryMk ty x = ok (UScalar.ofNatCore x h) := by
  unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  simp only [Aeneas.Std.UScalar.check_bounds, decide_eq_true_eq]
  rw [dif_pos h]
  rfl

/-- UScalar addition reduces to `tryMk` of the sum of the underlying nat values. -/
theorem uscalar_add_eq (a b : Std.Usize) :
    (a + b : Result Std.Usize) =
      match a with
      | UScalar.mk x => match b with
          | UScalar.mk y => UScalar.tryMk _ (x.toNat + y.toNat) := rfl

/-- The successor index value in the loop, when there is no overflow. -/
theorem succ_result {i : Std.Usize} (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) =
      ok (UScalar.ofNatCore (i.val + 1) h) := by
  rw [uscalar_add_eq]
  cases i with
  | mk x =>
    dsimp only
    rw [tryMk_lt]
    rfl

theorem body_lt (nums : Slice Std.I64) (total : Std.I64) (i : Std.Usize)
    (h : i.val < nums.val.length) :
    Aegis.XorGame.xor_game_loop.body nums total i =
      (do let i3 ← i + 1#usize; ok (cont (total ^^^ nums.val[i.val], i3)) :
        Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)) := by
  unfold Aegis.XorGame.xor_game_loop.body
  have hlt : i < (Slice.len nums) := by
    apply (Bvify.Usize.lt_bv i (Slice.len nums)).mpr
    have hv : (Slice.len nums).val = nums.val.length := len_val nums
    show i.val < (Slice.len nums).val
    rw [hv]
    exact h
  rw [if_pos hlt]
  simp only [index_usize_lt (nums := nums) h, lift, bind_ok]

/-- The XOR-foldr computed by the loop from index `i` to the end. -/
def xorFold (l : List Std.I64) (t : Std.I64) : Std.I64 :=
  l.foldr (fun x a => x ^^^ a) t

/-- XOR is commutative on `Std.I64`. -/
theorem xor_comm64 (a b : Std.I64) : a ^^^ b = b ^^^ a := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  have h : (a#iscalar ^^^ b#iscalar).bv = (b#iscalar ^^^ a#iscalar).bv := by
    show a ^^^ b = b ^^^ a
    exact BitVec.xor_comm _ _
  exact congrArg IScalar.mk h

/-- XOR is associative on `Std.I64`. -/
theorem xor_assoc64 (a b c : Std.I64) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
  have h : ((a#iscalar) ^^^ (b#iscalar) ^^^ (c#iscalar)).bv
      = ((a#iscalar) ^^^ ((b#iscalar) ^^^ (c#iscalar))).bv := by
    show a ^^^ b ^^^ c = a ^^^ (b ^^^ c)
    exact BitVec.xor_assoc _ _ _
  exact congrArg IScalar.mk h

/-- Moving a prefix element through the accumulator of the XOR-foldr. -/
theorem xorFold_shift (x : Std.I64) (l : List Std.I64) (acc : Std.I64) :
    xorFold l (acc ^^^ x) = x ^^^ xorFold l acc := by
  induction l generalizing acc with
  | nil => simp only [xorFold, List.foldr_nil]; exact xor_comm64 acc x
  | cons y L ih =>
    show y ^^^ xorFold L (acc ^^^ x) = x ^^^ (y ^^^ xorFold L acc)
    rw [ih]
    rw [show y ^^^ (x ^^^ xorFold L acc) = (y ^^^ x) ^^^ xorFold L acc from
      (xor_assoc64 y x (xorFold L acc)).symm,
      xor_comm64 y x, xor_assoc64]

/-- The signed value of a `Std.I64` is its underlying `BitVec.toInt`. -/
theorem val_eq_bv_toInt (v : Std.I64) : v.val = v.bv.toInt := rfl

/-- For a nonnegative `Std.I64`, the integer value equals the unsigned `BitVec.toNat`. -/
theorem val_toNat_eq_bv_toNat (v : Std.I64) (h : 0 ≤ v.val) :
    v.val.toNat = v.bv.toNat := by
  have hv : v.val = v.bv.toInt := rfl
  rw [hv] at h ⊢
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · next hlt => rfl
  · next hge =>
    exfalso
    have hbound : v.bv.toNat < 2 ^ IScalarTy.I64.numBits :=
      BitVec.toNat_lt_twoPow_of_le (le_refl _)
    have h2 : ((v.bv.toNat : ℤ) - 2 ^ IScalarTy.I64.numBits) < 0 := by
      have : (v.bv.toNat : ℤ) < 2 ^ IScalarTy.I64.numBits := by exact_mod_cast hbound
      linarith
    have heq : v.bv.toInt = (v.bv.toNat : ℤ) - 2 ^ IScalarTy.I64.numBits := by
      rw [BitVec.toInt_eq_toNat_cond, if_neg hge]; rfl
    rw [heq] at h
    linarith

/-- The XOR of two `Std.I64` values bounded by `2^16` is again nonnegative and
    bounded by `2^16`, and its natural value is the Nat XOR of the natural values. -/
theorem xor_step (x y : Std.I64) (hx0 : 0 ≤ x.val) (hx1 : x.val < 2 ^ 16)
    (hy0 : 0 ≤ y.val) (hy1 : y.val < 2 ^ 16) :
    0 ≤ (x ^^^ y).val ∧ (x ^^^ y).val < 2 ^ 16 ∧
      (x ^^^ y).val.toNat = x.val.toNat ^^^ y.val.toNat := by
  have hxb : x.bv.toNat < 2 ^ 16 := by
    have he := val_toNat_eq_bv_toNat x hx0
    have : x.val.toNat < 2 ^ 16 := by omega
    omega
  have hyb : y.bv.toNat < 2 ^ 16 := by
    have he := val_toNat_eq_bv_toNat y hy0
    have : y.val.toNat < 2 ^ 16 := by omega
    omega
  have hxyb : (x ^^^ y).bv.toNat < 2 ^ 16 := by
    have heq : (x ^^^ y).bv.toNat = x.bv.toNat ^^^ y.bv.toNat := BitVec.toNat_xor _ _
    rw [heq]
    exact Nat.xor_lt_two_pow hxb hyb
  have hxy0 : 0 ≤ (x ^^^ y).val := by
    rw [val_eq_bv_toInt]
    rw [BitVec.toInt_eq_toNat_cond]
    rw [if_pos]
    · positivity
    · have hle : (2 : ℕ) ^ 16 ≤ 2 ^ IScalarTy.I64.numBits :=
        Nat.pow_le_pow_right (by norm_num) (by decide)
      nlinarith [hxyb]
  have hnatval : (x ^^^ y).val.toNat = x.val.toNat ^^^ y.val.toNat := by
    rw [val_toNat_eq_bv_toNat _ hxy0]
    have h1 : (x ^^^ y).bv.toNat = x.bv.toNat ^^^ y.bv.toNat := BitVec.toNat_xor _ _
    rw [h1, val_toNat_eq_bv_toNat _ hx0, val_toNat_eq_bv_toNat _ hy0]
  have hbound16 : (x ^^^ y).val < 2 ^ 16 := by
    have he := val_toNat_eq_bv_toNat _ hxy0
    have : (x ^^^ y).val.toNat < 2 ^ 16 := by rw [he]; exact hxyb
    omega
  exact ⟨hxy0, hbound16, hnatval⟩

/-- Bridge lemma: the natural value of the I64 XOR-fold equals the Nat XOR-fold,
    and the running value stays bounded by `2^16`, given nonnegative bounded inputs. -/
theorem xorFold_bridge (l : List Std.I64) (t : Std.I64)
    (ht0 : 0 ≤ t.val) (ht1 : t.val < 2 ^ 16)
    (helt : ∀ x ∈ l, 0 ≤ x.val ∧ x.val < 2 ^ 16) :
    0 ≤ (xorFold l t).val ∧ (xorFold l t).val < 2 ^ 16 ∧
      (xorFold l t).val.toNat = l.foldr (fun x a => x.val.toNat ^^^ a) t.val.toNat := by
  induction l generalizing t with
  | nil =>
    refine ⟨ht0, ht1, ?_⟩
    simp [xorFold]
  | cons z L ih =>
    have hz := helt z (List.mem_cons_self)
    have hL : ∀ x ∈ L, 0 ≤ x.val ∧ x.val < 2 ^ 16 := fun x hx => helt x (List.mem_cons_of_mem z hx)
    obtain ⟨htbound0, htbound, htnat⟩ := ih t ht0 ht1 hL
    obtain ⟨hxy0, hxybound, hxynat⟩ := xor_step z (xorFold L t) hz.1 hz.2 htbound0 htbound
    have hdef : xorFold (z :: L) t = z ^^^ xorFold L t := by
      simp [xorFold]
    rw [hdef]
    refine ⟨hxy0, hxybound, ?_⟩
    rw [hxynat]
    simp only [List.foldr_cons]
    rw [htnat]

/-- The loop computes the XOR-foldr of the suffix, when `i` is within bounds. -/
theorem loop_eq (nums : Slice Std.I64)
    (hlen : nums.val.length < 2 ^ 32) :
    ∀ (n : ℕ) (total : Std.I64) (i : Std.Usize), i.val + n = nums.val.length →
      Aegis.XorGame.xor_game_loop nums total i = ok (xorFold (nums.val.drop i.val) total) := by
  intro n
  induction n with
  | zero =>
    intro total i hn
    have hlen : i.val = nums.val.length := by omega
    have hge : ¬ (i < (Slice.len nums)) := by
      intro hlt
      have : i.val < (Slice.len nums).val := (Bvify.Usize.lt_bv i (Slice.len nums)).mp hlt
      rw [len_val] at this; omega
    rw [show Aegis.XorGame.xor_game_loop nums total i
          = Aeneas.Std.loop
              (fun (p : Std.I64 × Std.Usize) => Aegis.XorGame.xor_game_loop.body nums p.1 p.2)
              (total, i) from rfl]
    rw [loop_unfold]
    unfold Aegis.XorGame.xor_game_loop.body
    rw [if_neg hge]
    simp only [bind_ok]
    show ok total = ok (xorFold (nums.val.drop i.val) total)
    rw [hlen]
    simp [xorFold]
  | succ m ih =>
    intro total i hn
    have hlt : i.val < nums.val.length := by omega
    have hge : i < (Slice.len nums) := by
      apply (Bvify.Usize.lt_bv i (Slice.len nums)).mpr
      show i.val < (Slice.len nums).val
      rw [len_val]; exact hlt
    have hbound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      have hge32 : 32 ≤ UScalarTy.Usize.numBits := by
        rw [heq]
        rcases System.Platform.numBits_eq with h | h
        · omega
        · omega
      have : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hge32
      omega
    have hsucc : (i + 1#usize : Result Std.Usize) =
        ok (UScalar.ofNatCore (i.val + 1) hbound) := succ_result hbound
    rw [show Aegis.XorGame.xor_game_loop nums total i
          = Aeneas.Std.loop
              (fun (p : Std.I64 × Std.Usize) => Aegis.XorGame.xor_game_loop.body nums p.1 p.2)
              (total, i) from rfl]
    rw [loop_unfold, body_lt nums total i hlt, hsucc]
    simp only [bind_ok]
    have hidx : (UScalar.ofNatCore (i.val + 1) hbound).val = i.val + 1 := rfl
    set s : Std.Usize := UScalar.ofNatCore (i.val + 1) hbound with hs
    have hih := ih (total ^^^ nums.val[i.val]) s (by rw [hidx]; omega)
    show Aegis.XorGame.xor_game_loop nums (total ^^^ nums.val[i.val]) s = _
    rw [hih]
    congr 1
    rw [hidx]
    have hcons := List.drop_eq_getElem_cons (i := i.val) (l := nums.val) hlt
    rw [show nums.val.drop i.val = nums.val[i.val] :: nums.val.drop (i.val + 1) from hcons]
    show xorFold (nums.val.drop (i.val + 1)) (total ^^^ nums.val[i.val])
        = nums.val[i.val] ^^^ xorFold (nums.val.drop (i.val + 1)) total
    exact xorFold_shift (nums.val[i.val]) (nums.val.drop (i.val + 1)) total

/-- The loop, started at index `0` with accumulator `0`, computes the full XOR-foldr. -/
theorem loop_eq_zero (nums : Slice Std.I64) (hlen : nums.val.length < 2 ^ 32) :
    Aegis.XorGame.xor_game_loop nums (0#i64) (0#usize) = ok (xorFold nums.val (0#i64)) := by
  have h := loop_eq nums hlen nums.val.length (0#i64) (0#usize) (by simp [len_val])
  simpa using h

/-- The natural value of the full XOR-fold equals the Nat XOR-fold of the elements. -/
theorem xorFold_nat_eq (nums : Slice Std.I64)
    (hval : ∀ (i : ℕ) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    (xorFold nums.val (0#i64)).val.toNat =
      nums.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 := by
  have helt : ∀ x ∈ nums.val, 0 ≤ x.val ∧ x.val < 2 ^ 16 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact hval i hi
  exact (xorFold_bridge nums.val (0#i64) (by simp) (by norm_num) helt).2.2

/-- An I64 value of zero is characterised by its natural value being zero. -/
theorem xorFold_zero_iff (nums : Slice Std.I64)
    (hval : ∀ (i : ℕ) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    xorFold nums.val (0#i64) = (0#i64) ↔
      nums.val.foldr (fun x acc => x.val.toNat ^^^ acc) 0 = 0 := by
  have hbridge := xorFold_nat_eq nums hval
  have hnn : 0 ≤ (xorFold nums.val (0#i64)).val :=
    (xorFold_bridge nums.val (0#i64) (by norm_num) (by norm_num)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact hval i hi)).1
  constructor
  · intro h
    rw [h] at hbridge
    have : ((0#i64 : Std.I64)).val.toNat = 0 := by rfl
    rw [this] at hbridge
    exact hbridge.symm
  · intro h
    have h0 : (xorFold nums.val (0#i64)).val.toNat = 0 := by rw [hbridge]; exact h
    have hval0 : (xorFold nums.val (0#i64)).val = (0#i64 : Std.I64).val := by
      have : (xorFold nums.val (0#i64)).val = ((xorFold nums.val (0#i64)).val.toNat : ℤ) := by
        omega
      rw [this, h0]; rfl
    exact Aeneas.Std.IScalar.val_eq_imp _ _ hval0

end Aegis.XorGame

end -- Aegis.XorGame.Code.Correctness

/-!
# Specifications of `Aegis.XorGame.xor_game`

LeetCode problem `chalkboard-xor-game`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.XorGame

def xorAll (l : List Std.I64) : ℕ :=
  l.foldr (fun x acc => x.val.toNat ^^^ acc) 0

/-- The function returns a result r and r is true if and only if X = 0 or len(nums) is even, where X is the bitwise XOR of all elements of nums: X = nums[0] XOR nums[1] XOR ... XOR nums[len(nums)-1]. Thus r is exactly the truth value of Alice winning the chalkboard game under optimal play.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0 ∨ Even (Slice.len nums).val) := by
  have hlen : nums.val.length < 2 ^ 32 := by
    have h := Aegis.XorGame.len_val nums
    omega
  have hloop := Aegis.XorGame.loop_eq_zero nums hlen
  -- the result Boolean: true if xor-fold is zero, else parity of the length
  refine ⟨if Aegis.XorGame.xorFold nums.val (0#i64) = (0#i64) then true
            else decide ((Slice.len nums).val % 2 = 0), ?_, ?_⟩
  · -- compute the game result
    unfold Aegis.XorGame.xor_game
    rw [hloop]
    simp only [bind_ok]
    by_cases hz : Aegis.XorGame.xorFold nums.val (0#i64) = (0#i64)
    · rw [if_pos hz, if_pos hz]
    · rw [if_neg hz, if_neg hz]
      -- else branch: len % 2 result
      have hge : 1 ≤ UScalarTy.Usize.numBits := by
        have heq : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
        rcases System.Platform.numBits_eq with h | h <;> omega
      have hbnd : (Slice.len nums).val % 2 < 2 ^ UScalarTy.Usize.numBits := by
        have h2 : (2 : ℕ) ≤ 2 ^ UScalarTy.Usize.numBits := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hge
        omega
      have hmod := Aegis.XorGame.usize_mod_two (Slice.len nums) hbnd
      rw [hmod]
      simp only [bind_ok]
      -- goal: ok (decide (len%2=0)) = ok ((ofNatCore (len%2) h) = 0#usize)
      congr 1
      -- the UScalar equality is equivalent to `len % 2 = 0`
      have hval0 : ∀ (h : (Slice.len nums).val % 2 < 2 ^ UScalarTy.Usize.numBits),
          (UScalar.ofNatCore ((Slice.len nums).val % 2) h : Std.Usize).val
            = (Slice.len nums).val % 2 := fun _ => rfl
      have h0val : (0#usize : Std.Usize).val = 0 := rfl
      have heq : (UScalar.ofNatCore ((Slice.len nums).val % 2) hbnd
            = (0#usize : Std.Usize)) ↔ (Slice.len nums).val % 2 = 0 := by
        constructor
        · intro h
          have := congrArg (fun x : Std.Usize => x.val) h
          rw [hval0 _, h0val] at this
          exact this
        · intro h
          apply UScalar.val_eq_imp_iff.mpr
          rw [hval0, h0val]
          exact h
      rw [decide_eq_decide, heq]
  · -- the iff
    by_cases hz : Aegis.XorGame.xorFold nums.val (0#i64) = (0#i64)
    · rw [if_pos hz]
      have hxor0 : xorAll nums.val = 0 :=
        (Aegis.XorGame.xorFold_zero_iff nums hval).mp hz
      constructor
      · intro _; exact Or.inl hxor0
      · intro _; rfl
    · rw [if_neg hz]
      have hne : xorAll nums.val ≠ 0 := by
        intro h0; exact hz ((Aegis.XorGame.xorFold_zero_iff nums hval).mpr h0)
      have hpar : decide ((Slice.len nums).val % 2 = 0) = true ↔
          Even (Slice.len nums).val := by
        rw [Nat.even_iff]; simp
      rw [hpar]
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with h | h
        · exact absurd h hne
        · exact h

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0 ∨ Even (Slice.len nums).val)) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r and does not fail: there is no arithmetic overflow, out-of-bounds access, or panic.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∃ r, Aegis.XorGame.xor_game nums = ok r) := by
  sorry

/-- The function returns true.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Let X be the bitwise XOR of all elements of nums, and assume X = 0. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val = 0) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧ r = true := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val = 0), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧ r = true) := by
  sorry

/-- The function returns true if and only if X = 0, where X is the bitwise XOR of all elements of nums.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Assume len(nums) is odd. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hodd : Odd (Slice.len nums).val) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hodd : Odd (Slice.len nums).val), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ xorAll nums.val = 0)) := by
  sorry

/-- If the function returns false, then len(nums) is odd and X != 0, where X is the bitwise XOR of all elements of nums.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16) :
    ∀ r, Aegis.XorGame.xor_game nums = ok r → r = false →
      Odd (Slice.len nums).val ∧ xorAll nums.val ≠ 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16), ∀ r, Aegis.XorGame.xor_game nums = ok r → r = false →
      Odd (Slice.len nums).val ∧ xorAll nums.val ≠ 0) := by
  sorry

/-- The function returns true if and only if len(nums) is even.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Let X be the bitwise XOR of all elements of nums, and assume X != 0. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val ≠ 0) :
    ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ Even (Slice.len nums).val) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll nums.val ≠ 0), ∃ r, Aegis.XorGame.xor_game nums = ok r ∧
      (r = true ↔ Even (Slice.len nums).val)) := by
  sorry

/-- For every slice ys of 64-bit integers that is a permutation of nums (same length and same multiset of values), the function returns the same Boolean on nums and on ys: if r is the result for nums and s is the result for ys, then r = s.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64) (hperm : List.Perm nums.val ys.val) :
    ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64) (hperm : List.Perm nums.val ys.val), ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s) := by
  sorry

/-- For every integer x with 0 <= x < 2^16, if ys is the slice obtained by appending x twice to nums, then the function returns the same Boolean on nums and on ys.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). Assume len(nums) <= 998. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hlen : (Slice.len nums).val ≤ 998) :
    ∀ (x : Std.I64), 0 ≤ x.val → x.val < 2 ^ 16 →
      ∀ (ys : Slice Std.I64), ys.val = nums.val ++ [x, x] →
        ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
          r = s := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (hlen : (Slice.len nums).val ≤ 998), ∀ (x : Std.I64), 0 ≤ x.val → x.val < 2 ^ 16 →
      ∀ (ys : Slice Std.I64), ys.val = nums.val ++ [x, x] →
        ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
          r = s) := by
  sorry

/-- For every slice ys of 64-bit integers satisfying the same constraints, if the bitwise XOR of all elements of ys equals the bitwise XOR of all elements of nums and len(ys) has the same parity as len(nums), then the function returns the same Boolean on nums and on ys.
  Preconditions: nums is a slice of 64-bit integers satisfying 1 <= len(nums) <= 1000 and, for every i with 0 <= i < len(nums), 0 <= nums[i] < 2^16 (65536). -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64)
    (hlen_lo' : 1 ≤ (Slice.len ys).val)
    (hlen_hi' : (Slice.len ys).val ≤ 1000)
    (hval' : ∀ (i : ℕ) (hi : i < (Slice.len ys).val),
      0 ≤ (ys.val[i]'hi).val ∧ (ys.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll ys.val = xorAll nums.val)
    (hpar : Even (Slice.len ys).val ↔ Even (Slice.len nums).val) :
    ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lo : 1 ≤ (Slice.len nums).val)
    (hlen_hi : (Slice.len nums).val ≤ 1000)
    (hval : ∀ (i : ℕ) (hi : i < (Slice.len nums).val),
      0 ≤ (nums.val[i]'hi).val ∧ (nums.val[i]'hi).val < 2 ^ 16)
    (ys : Slice Std.I64)
    (hlen_lo' : 1 ≤ (Slice.len ys).val)
    (hlen_hi' : (Slice.len ys).val ≤ 1000)
    (hval' : ∀ (i : ℕ) (hi : i < (Slice.len ys).val),
      0 ≤ (ys.val[i]'hi).val ∧ (ys.val[i]'hi).val < 2 ^ 16)
    (hxor : xorAll ys.val = xorAll nums.val)
    (hpar : Even (Slice.len ys).val ↔ Even (Slice.len nums).val), ∀ r s, Aegis.XorGame.xor_game nums = ok r → Aegis.XorGame.xor_game ys = ok s →
      r = s) := by
  sorry

end AegisSpec.XorGame
