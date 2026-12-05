import Aegis.CheckIfPangram.Code.Funs
import Aeneas

/-
Proof of `spec_2` (check-if-the-sentence-is-pangram).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.PangramTerm

/-!
Termination infrastructure for computations expressed as fixed points of
monotone functions, specialized to the `Result = ITree RustEffect` monad used
by the Aeneas-compiled functions.
-/

open Lean.Order Aeneas Aeneas.Std ControlFlow

theorem slice_set_length (s : Slice Bool) (i : Std.Usize) (x : Bool) :
    (s.set i x).length = s.length := by
  simp only [Slice.length, Slice.set_val_eq, List.length_set]

theorem usize_numBits_ge : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits :=
  System.Platform.le_numBits

/-- When the `Usize` index is in bounds, `Slice.index_usize` returns `ok`. -/
theorem slice_index_usize_ok {α : Type u} {v : Slice α} (i : Std.Usize)
    (h : i.val < v.val.length) :
    ∃ c : α, Slice.index_usize v i = Result.ok c := by
  have heq : v[i]? = some v.val[i.val] := List.getElem?_eq_getElem h
  unfold Slice.index_usize
  rw [heq]
  exact ⟨_, rfl⟩






/-- Monadic addition of a `Std.Usize` with the literal `1` returns `ok` of the
value whose underlying `Nat` is `i.val + 1` (given the result fits in the word). -/
theorem usize_add_one (i : Std.Usize)
    (hb : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    ∃ w : Std.Usize, (i + 1#usize : Result Std.Usize) = Result.ok w ∧ w.val = i.val + 1 := by
  refine ⟨⟨i.val + 1, hb⟩, ?_, rfl⟩
  -- the add reduces to ok
  show UScalar.add i (1#usize) = Result.ok _
  unfold UScalar.add UScalar.tryMk
  have hval : (↑(1#usize) : ℕ) = 1 := rfl
  rw [hval]
  simp only [Aeneas.Std.UScalar.tryMkOpt]
  have hcb : Aeneas.Std.UScalar.check_bounds UScalarTy.Usize (↑i + 1) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hb
  rw [dif_pos hcb]
  rfl

/-- In-bounds read of a `Vec Bool` via the slice index returns `ok`. -/
theorem slice_index_ok (s : alloc.vec.Vec Bool) (i : Std.Usize)
    (h : i.val < s.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) s i
      = Result.ok (s.val[i.val]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index
  show s.slice.index_usize i = _
  unfold Slice.index_usize
  have heq : s.slice[i]? = some s.slice.val[i.val] :=
    List.getElem?_eq_getElem (by exact h)
  rw [heq]
  rfl

/-- Monomorphic subtraction of two `Std.U8` values, when there is no underflow,
returns `ok` of the truncated difference. -/
theorem usize_sub_of_le (x y : Std.U8) (h : y.val ≤ x.val)
    (hb : x.val - y.val < 2 ^ Aeneas.Std.UScalarTy.U8.numBits) :
    ∃ w : Std.U8, (x - y : Result Std.U8) = Result.ok w ∧ w.val = x.val - y.val := by
  have heq : (x - y : Result Std.U8)
      = Result.ok (BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)#uscalar) := by
    show UScalar.sub x y = _
    rw [UScalar.sub, if_neg (by omega)]
  have htn : (BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)).toNat
      = (x.val - y.val) % 2 ^ UScalarTy.U8.numBits := BitVec.toNat_ofNat _ _
  have hbnd : (BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)).toNat
      < 2 ^ UScalarTy.U8.numBits := by
    rw [htn]; exact Nat.mod_lt _ (by positivity)
  have heqval : (BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)).toNat
      = x.val - y.val := by rw [htn, Nat.mod_eq_of_lt hb]
  refine ⟨⟨(BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)).toNat, hbnd⟩, heq, ?_⟩
  show (BitVec.ofNat UScalarTy.U8.numBits (x.val - y.val)).toNat = x.val - y.val
  exact heqval

namespace Dev.PangramTerm

/-- Casting a `UScalar` into a larger word preserves its value. -/
theorem uscalar_cast_val {src_ty tgt_ty : UScalarTy} (x : UScalar src_ty)
    (hlt : x.val < tgt_ty.numBits) :
    (UScalar.cast tgt_ty x).val = x.val := by
  have hlt : x.val < tgt_ty.numBits := hlt
  show (UScalar.cast tgt_ty x).val = x.val
  unfold UScalar.cast
  show (BitVec.zeroExtend tgt_ty.numBits x.bv).toNat = x.val
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hxeq : x.bv.toNat = ↑x := rfl
  have hlt2 : x.bv.toNat < 2 ^ tgt_ty.numBits := by
    have h := hlt
    have hlb : tgt_ty.numBits < 2 ^ tgt_ty.numBits := Nat.lt_two_pow_self
    omega
  rw [Nat.mod_eq_of_lt hlt2, hxeq]

/-- One unfolding step of an `Aeneas.Std.loop`, via the generated equation
lemma `Aeneas.Std.loop.eq_def`. -/
theorem loop_step {α : Type*} {β : Type*}
    (body : α → Result (ControlFlow α β)) (a : α) :
    Aeneas.Std.loop body a =
      (do let r ← body a
          match r with
            | ControlFlow.cont x => Aeneas.Std.loop body x
            | ControlFlow.done x => Result.ok x) :=
  Aeneas.Std.loop.eq_def body a

/-- Every `Aeneas.Std.loop` over a well-founded measure returns an `ok`. -/
theorem loop_terminates {α : Type*} {β : Type*}
    (body : α → Result (ControlFlow α β)) (m : α → ℕ) (P : α → Prop)
    (hstep : ∀ a, P a → (∃ b, P b ∧ m b < m a ∧ body a = Result.ok (cont b)) ∨
        (∃ v, body a = Result.ok (done v))) :
    ∀ a, P a → ∃ v, Aeneas.Std.loop body a = Result.ok v := by
  intro a
  induction ha : m a using Nat.strong_induction_on generalizing a with
  | _ k IH =>
      subst ha
      intro hPa
      rcases hstep a hPa with ⟨b, hPb, hb, hbody⟩ | ⟨v, hbody⟩
      · rw [loop_step body a, hbody]
        simp only [Std.pure_bind]
        exact IH (m b) hb b rfl hPb
      · rw [loop_step body a, hbody]
        simp only [Std.pure_bind]
        exact ⟨v, rfl⟩

/-- Every `Aeneas.Std.loop` over a well-founded measure returns an `ok`
satisfying a result property `Q`, provided the step relation preserves it. -/
theorem loop_terminates_with {α : Type*} {β : Type*}
    (body : α → Result (ControlFlow α β)) (m : α → ℕ) (P : α → Prop)
    (Q : β → Prop)
    (hstep : ∀ a, P a → (∃ b, P b ∧ m b < m a ∧ body a = Result.ok (cont b)) ∨
        (∃ v, body a = Result.ok (done v) ∧ Q v)) :
    ∀ a, P a → ∃ v, Aeneas.Std.loop body a = Result.ok v ∧ Q v := by
  intro a
  induction ha : m a using Nat.strong_induction_on generalizing a with
  | _ k IH =>
      subst ha
      intro hPa
      rcases hstep a hPa with ⟨b, hPb, hb, hbody⟩ | ⟨v, hbody, hQ⟩
      · rw [loop_step body a, hbody]
        simp only [Std.pure_bind]
        obtain ⟨w, hw, hQw⟩ := IH (m b) hb b rfl hPb
        exact ⟨w, hw, hQw⟩
      · rw [loop_step body a, hbody]
        simp only [Std.pure_bind]
        exact ⟨v, rfl, hQ⟩

/-- Reduction of `Vec.push` when the size check passes. -/
theorem vec_push_of_size {α : Type u} (s : alloc.vec.Vec α) (x : α)
    (hs : (decide ((s).length + 1 ≤ U32.max) || decide ((s).length + 1 ≤ Usize.max)) = true) :
    ∃ v, alloc.vec.Vec.push s x = Result.ok v ∧ v.length = s.length + 1 := by
  unfold alloc.vec.Vec.push
  simp only [hs]
  refine ⟨_, rfl, ?_⟩
  simp only [alloc.vec.Vec.length, List.concat_eq_append, alloc.vec.Vec.from_val,
    List.length_append, List.length_cons, List.length_nil, zero_add,
    Nat.add_left_cancel_iff]

open Aegis.CheckIfPangram Aeneas.Std in
theorem loop0_term (seen : alloc.vec.Vec Bool) (i : Std.Usize)
    (hseed : seen.length ≤ i.val) :
    ∃ v, check_if_pangram_loop0 seen i = Result.ok v := by
  refine loop_terminates (fun p => check_if_pangram_loop0.body p.1 p.2)
    (fun p => 26 - p.2.val) (fun p => p.1.length ≤ p.2.val) ?_ (seen, i) hseed
  intro a ha
  simp only [check_if_pangram_loop0.body]
  by_cases hlt : a.2 < 26#usize
  · left
    have hltval : a.2.val < 26 := by
      have hcast : (a.2 : Nat) < ((26#usize) : Nat) := by exact_mod_cast hlt
      simpa using hcast
    -- lower bound on the word size: `26 < 2 ^ numBits`
    have h26 : (26 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h := Aeneas.Std.UScalar.hmax (26#usize : Std.Usize)
      simpa using h
    have hb : a.2.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      omega
    -- the successor index, matching the body's `a.2 + 1#usize`
    obtain ⟨w, hadd, hwval⟩ := usize_add_one a.2 hb
    -- size check passes since a.1.length + 1 ≤ 26 ≤ U32.max
    have hsize : (decide ((a.1).length + 1 ≤ U32.max) || decide ((a.1).length + 1 ≤ Usize.max)) = true := by
      have hmax : Std.U32.max = 4294967295 := by
        simp [Std.U32.max, Std.U32.numBits]
      have h1 : a.1.length + 1 ≤ U32.max := by
        have hd : (a.1.length : ℕ) ≤ a.2.val := ha
        rw [hmax]; omega
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl h1
    obtain ⟨v, hpush, hlen⟩ := vec_push_of_size a.1 false hsize
    refine ⟨(v, w), ?_, ?_, ?_⟩
    · -- invariant preserved
      show v.length ≤ w.val
      rw [hlen]
      have hd : (a.1.length : ℕ) ≤ a.2.val := ha
      have he : w.val = a.2.val + 1 := hwval
      omega
    · -- measure decreases
      show 26 - w.val < 26 - a.2.val
      rw [hwval]
      omega
    · -- body reduces to ok (cont ...)
      rw [if_pos hlt, hpush, hadd]
      simp only [Std.pure_bind]
  · right
    rw [if_neg hlt]
    exact ⟨a.1, rfl⟩

/-- In-bounds mutual write of a `Vec Bool` returns `ok` of some back function. -/
theorem slice_index_mut_ok (s : alloc.vec.Vec Bool) (pos : Std.Usize)
    (h : pos.val < s.length) :
    ∃ (b : Bool) (back : Bool → alloc.vec.Vec Bool),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) s pos
        = Result.ok (b, back) ∧
      ∀ o' : Bool, back o' = (⟨s.slice.set pos o'⟩ : alloc.vec.Vec Bool) := by
  have hsl : pos.val < s.slice.val.length := h
  have heq : s.slice[pos]? = some s.slice.val[pos.val] :=
    List.getElem?_eq_getElem hsl
  have hiu : s.slice.index_usize pos = Result.ok (s.slice.val[pos.val]) := by
    unfold Slice.index_usize
    rw [heq]
  refine ⟨s.slice.val[pos.val], fun o' => ⟨s.slice.set pos o'⟩, ?_, fun o' => rfl⟩
  -- the inner index_mut field value, reduced
  have hfield : (core.slice.index.SliceIndexUsizeSlice Bool).index_mut pos s.slice
      = Result.ok (s.slice.val[pos.val], s.slice.set pos) := by
    show (do let x ← s.slice.index_usize pos; Result.ok (x, s.slice.set pos)) = _
    rw [hiu]
    exact LawfulMonad.pure_bind _ _
  -- the outer index_mut reduces by pure_bind on hfield
  unfold alloc.vec.Vec.index_mut
  rw [hfield]
  exact LawfulMonad.pure_bind _ _

open Aegis.CheckIfPangram Aeneas.Std in
theorem loop1_term (sentence : Slice Std.U8) (seen : alloc.vec.Vec Bool) (idx : Std.Usize)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h_len : sentence.val.length ≤ 1000) (h_seen : 26 ≤ seen.length)
    (hseed : idx.val ≤ sentence.val.length) :
    ∃ v, check_if_pangram_loop1 sentence seen idx = Result.ok v ∧
      v.length = seen.length := by
  refine loop_terminates_with
    (fun p => check_if_pangram_loop1.body sentence p.1 p.2)
    (fun p => sentence.val.length - p.2.val)
    (fun p => p.2.val ≤ sentence.val.length ∧ 26 ≤ p.1.length ∧ p.1.length = seen.length)
    (fun v => v.length = seen.length) ?_
    (seen, idx) ⟨hseed, h_seen, rfl⟩
  intro a ha
  obtain ⟨ha, hseen1, hlen_eq⟩ := ha
  by_cases hlt : a.2 < (Slice.len sentence : Usize)
  · left
    have hlen : a.2.val < sentence.val.length := by
      have hcast : (a.2 : Nat) < ((Slice.len sentence : Usize) : Nat) := by exact_mod_cast hlt
      simpa using hcast
    have hle : a.2.val ≤ sentence.val.length := le_of_lt hlen
    -- bound for successor
    have h1000 : (1000 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h := Aeneas.Std.UScalar.hmax (1000#usize : Std.Usize)
      simpa using h
    have hb : a.2.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      omega
    obtain ⟨w, hadd, hwval⟩ := usize_add_one a.2 hb
    -- the byte read at index `a.2`
    have hsz : a.2.val < sentence.val.length := hlen
    obtain ⟨c', hc'⟩ := slice_index_usize_ok a.2 hsz
    -- bounds on the byte value: 97 ≤ c' ≤ 122
    have hbyte := h_lower a.2.val hsz
    have hgetval : (sentence.val.get ⟨a.2.val, hsz⟩).val = sentence.val[a.2.val]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hsz]
      rfl
    have hc_val : c'.val = sentence.val[a.2.val]! := by
      have heq : sentence.index_usize a.2 = Result.ok c' := hc'
      have hget : sentence[a.2]? = some sentence.val[a.2.val] :=
        List.getElem?_eq_getElem hsz
      unfold Slice.index_usize at heq
      rw [hget] at heq
      dsimp only at heq
      rw [Result.ok.injEq] at heq
      have hcc : c' = sentence.val[a.2.val] := heq.symm
      rw [hcc, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hsz]
      rfl
    have hc_lo : 97 ≤ c'.val := by
      have : (97 : ℕ) ≤ (sentence.val.get ⟨a.2.val, hsz⟩).val := hbyte.1
      rw [hgetval, ← hc_val] at this; exact this
    have hc_hi : c'.val ≤ 122 := by
      have : (sentence.val.get ⟨a.2.val, hsz⟩).val ≤ 122 := hbyte.2
      rw [hgetval, ← hc_val] at this; exact this
    -- the subtraction c' - 97 is well-defined
    have hsub : ((97#u8 : Std.U8)).val ≤ c'.val := by
      have : ((97#u8 : Std.U8)).val = 97 := rfl
      omega
    have hsub_lt : c'.val - 97 < 2 ^ Aeneas.Std.UScalarTy.U8.numBits := by
      have hle25 : c'.val - 97 ≤ 25 := by omega
      simpa [Std.U8.numBits] using (by omega : c'.val - 97 < 256)
    obtain ⟨c97, hc97, hc97val⟩ := usize_sub_of_le c' (97#u8) hsub hsub_lt
    -- the position `pos = cast (c' - 97)` fits into seen (≤ 25 < 26 ≤ seen.length)
    set pos : Std.Usize := UScalar.cast UScalarTy.Usize c97 with hpos
    have hpos_val : pos.val = c'.val - 97 := by
      show (UScalar.cast UScalarTy.Usize c97).val = c'.val - 97
      have hlt : c97.val < UScalarTy.Usize.numBits := by
        have hge : (32 : ℕ) ≤ UScalarTy.Usize.numBits := usize_numBits_ge
        have hval : c97.val ≤ 25 := by
          rw [hc97val]
          have : ((97#u8 : Std.U8)).val = 97 := rfl
          omega
        omega
      have hcastval : (UScalar.cast UScalarTy.Usize c97).val = c97.val :=
        uscalar_cast_val c97 hlt
      rw [hcastval, hc97val]
      rfl
    have hpos_lt : pos.val < a.1.length := by
      rw [hpos_val]; omega
    -- the index_mut returns some back function
    obtain ⟨bval, back, hmut, hbackeq⟩ := slice_index_mut_ok a.1 pos hpos_lt
    -- the body reduces step by step
    simp only [check_if_pangram_loop1.body, if_pos hlt]
    -- reduce index_usize bind first
    rw [hc']
    simp only [Std.pure_bind]
    -- the ifs on c' (conditions are `c ≥ 97#u8` and `c ≤ 122#u8`)
    rw [if_pos (by show c' ≥ (97#u8 : Std.U8); exact hc_lo),
        if_pos (by show c' ≤ (122#u8 : Std.U8); exact hc_hi),
        show (c' - (97#u8 : Std.U8) : Result Std.U8) = Result.ok c97 from hc97]
    simp only [Std.pure_bind]
    -- reduce the `lift (cast c97)` bind
    have hlift : (lift (UScalar.cast UScalarTy.Usize c97) : Result Std.Usize)
        = Result.ok (UScalar.cast UScalarTy.Usize c97) := rfl
    simp only [hlift, Std.pure_bind]
    rw [hmut]
    simp only [Std.pure_bind]
    rw [hadd]
    simp only [Std.pure_bind]
    -- now goal: ∃ b, invariants ∧ (do-block = ok (cont b))
    -- length of the back image equals a.1.length
    have hbacklen : ∀ o' : Bool, (back o').length = a.1.length := by
      intro o'
      rw [hbackeq o']
      simp only [alloc.vec.Vec.length, Function.const_apply]
      exact slice_set_length a.1.slice pos o'
    refine ⟨(back true, w), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · -- w.val ≤ length
      show w.val ≤ sentence.val.length
      have hwv : w.val = a.2.val + 1 := hwval
      omega
    · -- 26 ≤ (back true).length
      show 26 ≤ (back true).length
      rw [hbacklen]; exact hseen1
    · -- length preserved
      show (back true).length = seen.length
      rw [hbacklen]; exact hlen_eq
    · -- measure decreases
      show sentence.val.length - w.val < sentence.val.length - a.2.val
      have hwv : w.val = a.2.val + 1 := hwval
      omega
    · -- do-block reduces
      show Result.ok (back true) >>= (fun seen1 => Result.ok (cont (seen1, w)))
        = Result.ok (cont (back true, w))
      exact LawfulMonad.pure_bind _ _
  · right
    simp only [check_if_pangram_loop1.body, if_neg hlt]
    exact ⟨a.1, rfl, hlen_eq⟩

open Aegis.CheckIfPangram Aeneas.Std in
theorem loop2_term (seen : alloc.vec.Vec Bool) (j : Std.Usize)
    (h_seen : 26 ≤ seen.length) :
    ∃ v, check_if_pangram_loop2 seen j = Result.ok v := by
  refine loop_terminates (fun p => check_if_pangram_loop2.body seen p)
    (fun p => 26 - p.val) (fun p => 26 ≤ seen.length) ?_ j h_seen
  intro a ha
  by_cases hlt : a < 26#usize
  · -- in bounds: read a bit and split on its value
    have hltval : a.val < 26 := by
      have hcast : (a : Nat) < ((26#usize) : Nat) := by exact_mod_cast hlt
      simpa using hcast
    -- the index read
    have hltseen : a.val < seen.length := lt_of_lt_of_le hltval h_seen
    have hidx := slice_index_ok seen a hltseen
    set bval : Bool := seen.val[a.val] with hbval_def
    have hib : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen a
        = Result.ok bval := hidx
    -- bound for successor
    have h26 : (26 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      have h := Aeneas.Std.UScalar.hmax (26#usize : Std.Usize)
      simpa using h
    have hb : a.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
    obtain ⟨w, hadd, hwval⟩ := usize_add_one a hb
    rw [check_if_pangram_loop2.body, if_pos hlt, hib]
    simp only [Std.pure_bind]
    by_cases hbval : bval
    · -- b = true: continue
      left
      rw [if_pos hbval, hadd]
      simp only [Std.pure_bind]
      refine ⟨w, ha, ?_, ?_⟩
      · show 26 - w.val < 26 - a.val
        rw [hwval]; omega
      · rfl
    · -- b = false: terminate
      right
      rw [if_neg hbval]
      exact ⟨false, rfl⟩
  · right
    simp only [check_if_pangram_loop2.body, if_neg hlt]
    exact ⟨true, rfl⟩

open Aegis.CheckIfPangram Aeneas.Std in
/-- Generalized termination of loop0 with a length invariant on the output. -/
theorem loop0_term_len (s : alloc.vec.Vec Bool) (i : Std.Usize)
    (hseed : s.length ≤ i.val) (hi26 : i.val ≤ 26) :
    ∃ v, check_if_pangram_loop0 s i = Result.ok v ∧
      v.length = s.length + (26 - i.val) := by
  -- strong induction on the measure 26 - i.val, generalizing s and i
  have key : ∀ (k : ℕ) (s : alloc.vec.Vec Bool) (i : Std.Usize),
      26 - i.val = k → s.length ≤ i.val → i.val ≤ 26 →
      ∃ v, check_if_pangram_loop0 s i = Result.ok v ∧
        v.length = s.length + (26 - i.val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      intro s i hk hseed hi26
      rw [show check_if_pangram_loop0 s i
            = Aeneas.Std.loop (fun p => check_if_pangram_loop0.body p.1 p.2) (s, i)
            from rfl,
          loop_step (fun p => check_if_pangram_loop0.body p.1 p.2) (s, i)]
      simp only [check_if_pangram_loop0.body]
      by_cases hlt : i < 26#usize
      · rw [if_pos hlt]
        have hltval : i.val < 26 := by
          have hcast : (i : Nat) < ((26#usize) : Nat) := by exact_mod_cast hlt
          simpa using hcast
        have h26 : (26 : ℕ) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
          have h := Aeneas.Std.UScalar.hmax (26#usize : Std.Usize)
          simpa using h
        have hb : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
        obtain ⟨w, hadd, hwval⟩ := usize_add_one i hb
        have hsize : (decide ((s).length + 1 ≤ U32.max) ||
            decide ((s).length + 1 ≤ Usize.max)) = true := by
          have hmax : Std.U32.max = 4294967295 := by
            simp [Std.U32.max, Std.U32.numBits]
          have h1 : s.length + 1 ≤ U32.max := by
            have hd : (s.length : ℕ) ≤ i.val := hseed
            rw [hmax]; omega
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl h1
        obtain ⟨v, hpush, hlen⟩ := vec_push_of_size s false hsize
        -- recurse on (v, w)
        have hwk : 26 - w.val = k - 1 := by
          rw [hwval]; omega
        have hvseed : v.length ≤ w.val := by
          rw [hlen]
          have hd : (s.length : ℕ) ≤ i.val := hseed
          have he : w.val = i.val + 1 := hwval
          omega
        have hw26 : w.val ≤ 26 := by
          have he : w.val = i.val + 1 := hwval; omega
        obtain ⟨v', hv', hvlen⟩ := IH (k - 1) (by omega) v w hwk hvseed hw26
        refine ⟨v', ?_, ?_⟩
        · -- the do-block reduces to the recursive call
          simp only [hpush, hadd, Std.pure_bind]
          exact hv'
        · rw [hvlen, hlen, hwval]
          omega
      · rw [if_neg hlt]
        simp only [Std.pure_bind]
        refine ⟨s, rfl, ?_⟩
        -- terminated: i.val ≥ 26, combined with i.val ≤ 26 gives i.val = 26
        have hi_eq : i.val = 26 := by
          have hge : (26#usize : Std.Usize).val ≤ i.val := by
            have hnlt := not_lt.mp hlt
            have hcast : ((26#usize) : Nat) ≤ (i : Nat) := by exact_mod_cast hnlt
            simpa using hcast
          simp only [show ((26#usize) : Std.Usize).val = 26 from rfl] at hge
          omega
        rw [hi_eq]
        simp
  exact key (26 - i.val) s i rfl hseed hi26

open Aegis.CheckIfPangram Aeneas.Std in
/-- Termination of loop0 from a fresh vector, additionally giving the output
length, which is 26. -/
theorem loop0_new_term :
    ∃ v, check_if_pangram_loop0 (alloc.vec.Vec.new Bool) 0#usize = Result.ok v ∧
      v.length = 26 := by
  apply loop0_term_len
  · show (0:ℕ) ≤ (0#usize : Std.Usize).val
    exact Nat.zero_le _
  · show (0#usize : Std.Usize).val ≤ 26
    have : (0#usize : Std.Usize).val = 0 := rfl
    omega

end Dev.PangramTerm

end -- Aegis.PangramTerm

/-!
# Specifications of `Aegis.CheckIfPangram.check_if_pangram`

LeetCode problem `check-if-the-sentence-is-pangram`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

open Aegis.CheckIfPangram in
example : True := by
  trivial

open Aeneas.Std in
example : True := trivial

#check @Aeneas.Std.loop.eq_def

namespace AegisSpec.CheckIfPangram

def OccursIn (s : Slice Std.U8) (c : Std.U8) : Prop :=
  ∃ i : Nat, ∃ h : i < s.val.length, s.val.get ⟨i, h⟩ = c

def lettersOccurring (s : Slice Std.U8) : Finset Nat :=
  (s.val.map (fun b => b.val)).toFinset.filter (fun v => 97 ≤ v ∧ v ≤ 122)

def distinctLetterCount (s : Slice Std.U8) : Nat := (lettersOccurring s).card

/-- The function returns a result r and r = true if and only if, for every byte c with 97 <= c <= 122, there exists an index i with 0 <= i < len(sentence) and sentence[i] = c. Thus r is true exactly when the sentence contains at least one occurrence of each lowercase English letter from 'a' (97) through 'z' (122), and r is false otherwise.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_1 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122) :
    ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r ∧
      (r = true ↔ ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122), ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r ∧
      (r = true ↔ ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c)) := by
  sorry

/-- The function returns a result r: it does not fail, panic, or encounter an out-of-bounds index or arithmetic overflow on any input satisfying the preconditions.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_2 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122) :
    ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r := by
  -- Step 1: loop0 from a fresh vector returns a length-26 vector.
  obtain ⟨seen0, hloop0, _hlen0⟩ := Dev.PangramTerm.loop0_new_term
  -- Step 2: loop1 over that vector (index 0) terminates.
  have hseed1 : (0#usize : Std.Usize).val ≤ sentence.val.length := by
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    omega
  obtain ⟨seen1, hloop1, hlen1⟩ :=
    Dev.PangramTerm.loop1_term sentence seen0 0#usize h_lower h_len_hi
      (by rw [_hlen0]) hseed1
  -- Step 3: loop2 over that vector (index 0) terminates, giving the result.
  obtain ⟨r, hloop2⟩ :=
    Dev.PangramTerm.loop2_term seen1 0#usize (by rw [hlen1, _hlen0])
  refine ⟨r, ?_⟩
  -- chain the three monadic binds
  show Aegis.CheckIfPangram.check_if_pangram sentence = Result.ok r
  unfold Aegis.CheckIfPangram.check_if_pangram
  rw [hloop0]
  simp only [Std.pure_bind]
  rw [hloop1]
  simp only [Std.pure_bind]
  exact hloop2

theorem spec_2_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122), ∃ r : Bool, Aegis.CheckIfPangram.check_if_pangram sentence = ok r) := by
  sorry

/-- Whenever the function returns a result r with r = true, for every byte c with 97 <= c <= 122 there exists an index i with 0 <= i < len(sentence) and sentence[i] = c.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_3 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true) :
    ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true), ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) := by
  sorry

/-- Whenever the function returns a result r with r = false, there exists a byte c with 97 <= c <= 122 such that for every index i with 0 <= i < len(sentence), sentence[i] != c. That is, at least one lowercase English letter does not occur in sentence.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_4 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_false : r = false) :
    ∃ c : Std.U8, 97 ≤ c.val ∧ c.val ≤ 122 ∧
      ∀ (i : Nat) (hi : i < sentence.val.length),
        sentence.val.get ⟨i, hi⟩ ≠ c := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_false : r = false), ∃ c : Std.U8, 97 ≤ c.val ∧ c.val ≤ 122 ∧
      ∀ (i : Nat) (hi : i < sentence.val.length),
        sentence.val.get ⟨i, hi⟩ ≠ c) := by
  sorry

/-- Whenever the function returns a result r with r = true, len(sentence) >= 26.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_5 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true) :
    26 ≤ sentence.val.length := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_true : r = true), 26 ≤ sentence.val.length) := by
  sorry

/-- Whenever the function returns a result r and len(sentence) < 26, r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_6 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_short : sentence.val.length < 26) :
    r = false := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_short : sentence.val.length < 26), r = false) := by
  sorry

/-- Whenever the function returns a result r, if there exists a byte c such that for every index i with 0 <= i < len(sentence), sentence[i] = c, then r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_7 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_const : ∃ c : Std.U8, ∀ (i : Nat) (hi : i < sentence.val.length),
      sentence.val.get ⟨i, hi⟩ = c) :
    r = false := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_const : ∃ c : Std.U8, ∀ (i : Nat) (hi : i < sentence.val.length),
      sentence.val.get ⟨i, hi⟩ = c), r = false) := by
  sorry

/-- Whenever the function returns a result r, if for every byte c with 97 <= c <= 122 there exists an index i with 0 <= i < len(sentence) and sentence[i] = c, then r = true.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_8 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_pangram : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c) :
    r = true := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_pangram : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 → OccursIn sentence c), r = true) := by
  sorry

/-- If, for every byte c with 97 <= c <= 122, there exists i with 0 <= i < len(sentence) and sentence[i] = c if and only if there exists j with 0 <= j < len(sentence2) and sentence2[j] = c, then whenever the function returns a result r for sentence and a result r2 for sentence2, r = r2.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122; for the other slice sentence2, 1 <= len(sentence2) <= 1000 and every byte of sentence2 is in 97..122. -/
theorem spec_9 (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_same : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      (OccursIn sentence c ↔ OccursIn sentence2 c))
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2) :
    r = r2 := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_same : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      (OccursIn sentence c ↔ OccursIn sentence2 c))
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2), r = r2) := by
  sorry

/-- If every lowercase byte that occurs in sentence also occurs in sentence2 (formally, for every c with 97 <= c <= 122, if there exists i with 0 <= i < len(sentence) and sentence[i] = c then there exists j with 0 <= j < len(sentence2) and sentence2[j] = c), then whenever the function returns a result r for sentence and a result r2 for sentence2, r = true implies r2 = true.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122; for the other slice sentence2, 1 <= len(sentence2) <= 1000 and every byte of sentence2 is in 97..122. -/
theorem spec_10 (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_subset : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      OccursIn sentence c → OccursIn sentence2 c)
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2)
    (h_true : r = true) :
    r2 = true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (sentence : Slice Std.U8) (sentence2 : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (h2_len_lo : 1 ≤ sentence2.val.length)
    (h2_len_hi : sentence2.val.length ≤ 1000)
    (h2_lower : ∀ (j : Nat) (hj : j < sentence2.val.length),
      97 ≤ (sentence2.val.get ⟨j, hj⟩).val ∧ (sentence2.val.get ⟨j, hj⟩).val ≤ 122)
    (h_subset : ∀ c : Std.U8, 97 ≤ c.val → c.val ≤ 122 →
      OccursIn sentence c → OccursIn sentence2 c)
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2)
    (h_true : r = true), r2 = true) := by
  sorry

/-- Let sentence2 be the slice obtained by appending c to the end of sentence. Whenever the function returns a result r for sentence and a result r2 for sentence2, r = r2.
  Preconditions: 1 <= len(sentence) <= 1000; every byte of sentence is in 97..122; c is a byte with 97 <= c <= 122; len(sentence) < 1000; c occurs in sentence (there exists i with 0 <= i < len(sentence) and sentence[i] = c). -/
theorem spec_11 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (c : Std.U8) (hc_lo : 97 ≤ c.val) (hc_hi : c.val ≤ 122)
    (h_len_lt : sentence.val.length < 1000)
    (hc_occ : OccursIn sentence c)
    (sentence2 : Slice Std.U8)
    (h_sentence2 : sentence2.val = sentence.val ++ [c])
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2) :
    r = r2 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (c : Std.U8) (hc_lo : 97 ≤ c.val) (hc_hi : c.val ≤ 122)
    (h_len_lt : sentence.val.length < 1000)
    (hc_occ : OccursIn sentence c)
    (sentence2 : Slice Std.U8)
    (h_sentence2 : sentence2.val = sentence.val ++ [c])
    (r : Bool) (r2 : Bool)
    (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_run2 : Aegis.CheckIfPangram.check_if_pangram sentence2 = ok r2), r = r2) := by
  sorry

/-- Whenever the function returns a result r, if exactly 25 distinct byte values c with 97 <= c <= 122 occur in sentence (that is, exactly 25 different lowercase English letters have an occurrence), then r = false.
  Preconditions: 1 <= len(sentence) <= 1000; for every index i with 0 <= i < len(sentence), 97 <= sentence[i] <= 122. -/
theorem spec_12 (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_count : distinctLetterCount sentence = 25) :
    r = false := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (sentence : Slice Std.U8)
    (h_len_lo : 1 ≤ sentence.val.length)
    (h_len_hi : sentence.val.length ≤ 1000)
    (h_lower : ∀ (i : Nat) (hi : i < sentence.val.length),
      97 ≤ (sentence.val.get ⟨i, hi⟩).val ∧ (sentence.val.get ⟨i, hi⟩).val ≤ 122)
    (r : Bool) (h_run : Aegis.CheckIfPangram.check_if_pangram sentence = ok r)
    (h_count : distinctLetterCount sentence = 25), r = false) := by
  sorry

end AegisSpec.CheckIfPangram
