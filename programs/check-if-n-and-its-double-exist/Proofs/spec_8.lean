import Aegis.CheckIfExist.Code.Funs

/-
Proof of `spec_8` (check-if-n-and-its-double-exist).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckIfExist.Char

/-!
Characterization of `check_if_exist` in terms of Nat indices.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.CheckIfExist

namespace CheckIfExistChar

/-- Total value accessor. -/
def v (arr : Slice Std.I64) (k : Nat) : ℤ :=
  if h : k < arr.val.length then (arr.val[k]'h).val else 0

theorem len_val (arr : Slice Std.I64) : (Slice.len arr).val = arr.val.length := by
  rfl

theorem index_usize_eq (arr : Slice Std.I64) (idx : Std.Usize)
    (hk : idx.val < arr.val.length) :
    arr.index_usize idx = ok (arr.val[idx.val]'hk) := by
  unfold Slice.index_usize
  have hval := List.getElem?_eq_getElem hk
  cases ho : (↑arr)[↑idx]? with
  | none => exact absurd (ho ▸ hval) (by simp)
  | some v =>
    have hv : v = (↑arr)[↑idx] := by
      have := ho ▸ hval
      simpa using this
    rw [hv]
    rfl

/-- The monadic multiplication by 2, under a no-overflow bound, yields double the value. -/
theorem two_mul_eq (a : Std.I64)
    (hb : -1000 ≤ a.val ∧ a.val ≤ 1000) :
    ∀ b : Std.I64, (2#i64 * a) = ok b → b.val = 2 * a.val := by
  intro b h
  have h2 : (2#i64 * a) = Std.IScalar.mul (2#i64) a := rfl
  rw [h2, Std.IScalar.mul] at h
  unfold Std.IScalar.tryMk at h
  -- h : ofOption (tryMkOpt I64 (↑(2#i64) * ↑a)) overflow = ok b
  rw [Std.IScalar.tryMkOpt] at h
  -- need ↑(2#i64) = 2
  have htwo : ((2#i64 : Std.I64) : ℤ) = 2 := by
    exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 2 (of_decide_eq_true (id (Eq.refl true))))
  rw [htwo] at h
  -- now h : ofOption (if check_bounds I64 (2*↑a) then some (ofIntCore ...) else none) overflow = ok b
  unfold Std.IScalar.check_bounds at h
  have hlb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val := by
    have h64 : (IScalarTy.I64.numBits : Nat) = 64 := rfl
    rw [h64]
    have : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    nlinarith [hb.1]
  have hub : (2 : ℤ) * a.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have h64 : (IScalarTy.I64.numBits : Nat) = 64 := rfl
    rw [h64]
    have : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    nlinarith [hb.2]
  -- reduce the dependent if
  have hnb : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val ∧ 2 * a.val < 2 ^ (IScalarTy.I64.numBits - 1)) :=
    ⟨hlb, hub⟩
  have hdecide : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val ∧ 2 * a.val < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    simp only [decide_eq_true_eq]; exact hnb
  rw [dite_eq_left hdecide] at h
  -- h : ofOption (some (ofIntCore (2*a) _)) overflow = ok b
  have hok : (ok (Std.IScalar.ofIntCore (2 * a.val) hnb) : Result (IScalar IScalarTy.I64)) = ok b := h
  have hb2 : b = Std.IScalar.ofIntCore (2 * a.val) hnb := by
    exact Result.ok.injEq .. ▸ hok.symm
  rw [hb2]
  exact IScalar.ofInt_val_eq hnb

theorem loop_one_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    Aeneas.Std.loop body x =
      (body x >>= fun r => match r with
            | cont y => Aeneas.Std.loop body y
            | done y => ok y) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- The monadic increment of a `Std.Usize`, under a no-overflow bound, yields the successor. -/
theorem usize_add_one (j : Std.Usize)
    (hlt : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (j + 1#usize) = ok (⟨j.val + 1, hlt⟩ : Std.Usize) := by
  have hadd : (j + 1#usize) = UScalar.add j (1#usize) := rfl
  rw [hadd, UScalar.add]
  unfold UScalar.tryMk
  rw [UScalar.tryMkOpt]
  -- need the bounds check to pass
  have hone : ((1#usize : Std.Usize) : Nat) = 1 := rfl
  have hcheck : (UScalar.check_bounds UScalarTy.Usize (j.val + ((1#usize : Std.Usize) : Nat))) = true := by
    unfold UScalar.check_bounds
    simp only [decide_eq_true_eq, hone]
    exact hlt
  rw [dite_eq_left hcheck]
  rfl

/-- Value of `v` matches the actual element value when the index is in range. -/
theorem v_eq (arr : Slice Std.I64) (k : Nat) (hk : k < arr.val.length) :
    v arr k = (arr.val[k]'hk).val := by
  unfold v
  rw [dif_pos hk]

/-- The monadic multiplication by 2, under a no-overflow bound, produces the doubled value. -/
theorem two_mul_ok (a : Std.I64)
    (hb : -1000 ≤ a.val ∧ a.val ≤ 1000) :
    ∃ b : Std.I64, (2#i64 * a) = ok b ∧ b.val = 2 * a.val := by
  have h2 : (2#i64 * a) = Std.IScalar.mul (2#i64) a := rfl
  have htwo : ((2#i64 : Std.I64) : ℤ) = 2 := by
    exact IScalar.ofInt_val_eq (IScalar.bound_suffices IScalarTy.I64 2 (of_decide_eq_true (id (Eq.refl true))))
  have hlb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val := by
    have h64 : (IScalarTy.I64.numBits : Nat) = 64 := rfl
    rw [h64]
    have : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    nlinarith [hb.1]
  have hub : (2 : ℤ) * a.val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have h64 : (IScalarTy.I64.numBits : Nat) = 64 := rfl
    rw [h64]
    have : (2 : ℤ) ^ (64 - 1) = 9223372036854775808 := by norm_num
    nlinarith [hb.2]
  have hnb : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val ∧ 2 * a.val < 2 ^ (IScalarTy.I64.numBits - 1)) :=
    ⟨hlb, hub⟩
  have hdecide : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ 2 * a.val ∧ 2 * a.val < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    simp only [decide_eq_true_eq]; exact hnb
  refine ⟨Std.IScalar.ofIntCore (2 * a.val) hnb, ?_, IScalar.ofInt_val_eq hnb⟩
  rw [h2, Std.IScalar.mul]
  unfold Std.IScalar.tryMk
  rw [Std.IScalar.tryMkOpt, htwo]
  unfold Std.IScalar.check_bounds
  rw [dite_eq_left hdecide]
  rfl

/-- One step of the inner loop body, in the scanning case. -/
theorem inner_body_step (arr : Slice Std.I64) (n : Std.Usize) (i j : Std.Usize)
    (hnlen : n.val = arr.val.length)
    (hjn : j.val < n.val)
    (hin : i.val < n.val)
    (hnj : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hij : i.val ≠ j.val)
    (hbj : -1000 ≤ (arr.val[j.val]'(hnlen ▸ hjn)).val ∧ (arr.val[j.val]'(hnlen ▸ hjn)).val ≤ 1000) :
    check_if_exist_loop0_loop0.body arr n i false j =
      ok (cont ((decide ((arr.val[i.val]'(hnlen ▸ hin)).val = 2 * (arr.val[j.val]'(hnlen ▸ hjn)).val)),
              (⟨j.val + 1, by omega⟩ : Std.Usize))) := by
  unfold check_if_exist_loop0_loop0.body
  have hlt : j < n := hjn
  rw [if_pos hlt, if_neg (by simp : ¬ (false = true))]
  have hijne : i.val ≠ j.val := hij
  have hijt : (i != j) = true := bne_iff_ne.mpr (fun a => hijne (congrArg UScalar.val a))
  rw [if_pos hijt]
  rw [index_usize_eq arr i (hnlen ▸ hin), index_usize_eq arr j (hnlen ▸ hjn)]
  simp only [bind_ok]
  -- now reduce the mult bind and the increment bind
  obtain ⟨b, hbmul, hbval⟩ := two_mul_ok (arr.val[j.val]'(hnlen ▸ hjn)) hbj
  rw [hbmul]
  simp only [bind_ok]
  rw [usize_add_one j (by omega)]
  simp only [bind_ok]
  -- now the inner if: if (↑arr)[↑i] = b then ok true else ok false
  -- and the outer cont
  have hiff : ((arr.val[i.val]'(hnlen ▸ hin)) = b) ↔
      ((arr.val[i.val]'(hnlen ▸ hin)).val = 2 * (arr.val[j.val]'(hnlen ▸ hjn)).val) := by
    constructor
    · intro h; rw [h, hbval]
    · intro h
      have hv : ((arr.val[i.val]'(hnlen ▸ hin)).val) = b.val := by rw [hbval]; exact h
      exact Eq.symm (IScalar.val_eq_imp b (arr.val[i.val]'(hnlen ▸ hin)) (id (Eq.symm hv)))
  by_cases heq : (arr.val[i.val]'(hnlen ▸ hin)) = b
  · rw [if_pos heq, bind_ok]
    have hd : decide ((arr.val[i.val]'(hnlen ▸ hin)).val = 2 * (arr.val[j.val]'(hnlen ▸ hjn)).val) = true := by
      rw [decide_eq_true_eq]; exact hiff.mp heq
    rw [hd]
  · rw [if_neg heq, bind_ok]
    have hd : decide ((arr.val[i.val]'(hnlen ▸ hin)).val = 2 * (arr.val[j.val]'(hnlen ▸ hjn)).val) = false := by
      rw [decide_eq_false_iff_not]; exact fun hp => heq (hiff.mpr hp)
    rw [hd]

/-- One step of the inner loop body, when `i = j` (the scan at `j` is skipped). -/
theorem inner_body_step_eq (arr : Slice Std.I64) (n : Std.Usize) (i j : Std.Usize)
    (hnlen : n.val = arr.val.length)
    (hjn : j.val < n.val)
    (hnj : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hij : i.val = j.val) :
    check_if_exist_loop0_loop0.body arr n i false j =
      ok (cont (false, (⟨j.val + 1, by omega⟩ : Std.Usize))) := by
  unfold check_if_exist_loop0_loop0.body
  have hlt : j < n := hjn
  rw [if_pos hlt, if_neg (by simp : ¬ (false = true))]
  have hijt : ¬ ((i != j) = true) := by
    rw [bne_iff_ne]; simp [hij]
  rw [if_neg hijt]
  -- found1 ← ok false, then j1 ← j+1
  simp only [bind_ok]
  rw [usize_add_one j (by omega)]
  simp only [bind_ok]

/-- Characterization of the inner loop: it scans indices `k` from `j` up to `n`,
looking for `k ≠ i` with `v arr i = 2 * v arr k`.  The `found` bit carries whether
a matching index has already been seen. -/
theorem inner_spec (arr : Slice Std.I64) (n : Std.Usize) (i : Std.Usize)
    (hnlen : n.val = arr.val.length)
    (hin : i.val < n.val)
    (hnbig : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (j : Std.Usize) (hjn : j.val ≤ n.val) (found : Bool) :
    check_if_exist_loop0_loop0 arr n found i j =
      ok (decide (found = true ∨ ∃ k < n.val, j.val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k)) := by
  -- strong induction on n.val - j.val
  obtain ⟨m, hm⟩ : ∃ m, j.val + m = n.val := ⟨n.val - j.val, by omega⟩
  induction m generalizing j found with
  | zero =>
    -- j.val = n.val: loop terminates immediately
    have hjn' : ¬ (j < n) := by
      show ¬ (j.val < n.val); omega
    unfold check_if_exist_loop0_loop0
    rw [loop_one_step]
    simp only []
    -- body returns done since j ≥ n
    have hbody : check_if_exist_loop0_loop0.body arr n i found j = ok (done found) := by
      unfold check_if_exist_loop0_loop0.body
      rw [if_neg hjn']
    rw [hbody, bind_tc_ok]
    -- match reduces done found → ok found
    show (ok found : Result Bool) = _
    have hfalse : decide (found = true ∨ ∃ k < n.val, j.val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k)
        = found := by
      rcases found with _ | _
      · rw [decide_eq_false_iff_not]
        rintro ⟨k, hk, hjk, _, _⟩; omega
      · rw [decide_eq_true_eq]; left; rfl
    rw [hfalse]
  | succ m ih =>
    -- j.val < n.val
    have hjn_lt : j.val < n.val := by omega
    have hjn_le : (⟨j.val + 1, by omega⟩ : Std.Usize).val ≤ n.val := by
      show j.val + 1 ≤ n.val; omega
    unfold check_if_exist_loop0_loop0
    rw [loop_one_step]
    simp only []
    rcases found with _ | _
    · -- found = false: scan
      by_cases hij : i.val = j.val
      · -- i = j: body skips scanning j
        have hstep := inner_body_step_eq arr n i j hnlen hjn_lt hnbig hij
        rw [hstep, bind_tc_ok]
        simp only []
        have hidx : (⟨j.val + 1, by omega⟩ : Std.Usize).val + m = n.val := by
          show j.val + 1 + m = n.val; omega
        rw [show (Aeneas.Std.loop _ ((false, ⟨j.val + 1, by omega⟩) : Bool × Std.Usize))
              = check_if_exist_loop0_loop0 arr n false i (⟨j.val + 1, by omega⟩) from rfl,
              ih (found := false) _ hjn_le hidx]
        congr 1
        -- both sides have dead `false = true ∨` prefix; the ∃ parts agree since k=j excluded
        apply Bool.decide_congr
        constructor
        · rintro (_ | ⟨k, hk, hjk, hik, hv⟩)
          · exact absurd ‹false = true› (by decide)
          · right
            refine ⟨k, hk, ?_, hik, hv⟩
            rcases Nat.lt_or_ge j.val k with h | h
            · omega
            · have : k ≠ j.val := fun h => hik (by rw [hij, h])
              omega
        · rintro (_ | ⟨k, hk, hjk, hik, hv⟩)
          · exact absurd ‹false = true› (by decide)
          · right
            refine ⟨k, hk, ?_, hik, hv⟩
            omega
      · -- i ≠ j: body scans j
        have hstep := inner_body_step arr n i j hnlen hjn_lt hin hnbig hij
          (hbounds j.val (hnlen ▸ hjn_lt))
        rw [hstep, bind_tc_ok]
        simp only []
        have hidx : (⟨j.val + 1, by omega⟩ : Std.Usize).val + m = n.val := by
          show j.val + 1 + m = n.val; omega
        rw [show (Aeneas.Std.loop _ ((decide _ , ⟨j.val + 1, by omega⟩) : Bool × Std.Usize))
              = check_if_exist_loop0_loop0 arr n (decide _) i (⟨j.val + 1, by omega⟩) from rfl,
              ih (found := decide _) _ hjn_le hidx]
        congr 1
        -- decide (decide(match) ∨ ∃ at j+1) = decide (∃ at j)
        apply Bool.decide_congr
        have hval : (⟨j.val + 1, by omega⟩ : Std.Usize).val = j.val + 1 := rfl
        constructor
        · rintro (hmatch | ⟨k, hk, hjk, hik, hv⟩)
          · -- match at j ⇒ k = j works
            right
            have hd : decide ((arr.val[i.val]'(hnlen ▸ hin)).val = 2 * (arr.val[j.val]'(hnlen ▸ hjn_lt)).val) = true := hmatch
            rw [decide_eq_true_eq] at hd
            refine ⟨j.val, hjn_lt, le_refl _, hij, ?_⟩
            rw [v_eq, v_eq]
            simpa [hval] using hd
          · right
            refine ⟨k, hk, ?_, hik, hv⟩
            omega
        · rintro (_ | ⟨k, hk, hjk, hik, hv⟩)
          · exact absurd ‹false = true› (by decide)
          · rcases Nat.lt_or_ge j.val k with h | h
            · right; exact ⟨k, hk, by omega, hik, hv⟩
            · -- k = j.val (since j ≤ k < n and not j < k)
              have hkeq : k = j.val := by omega
              subst hkeq
              left
              show decide _ = true
              rw [decide_eq_true_eq]
              rw [v_eq, v_eq] at hv
              simpa [hval] using hv
    · -- found = true: loop terminates immediately
      have hbody : check_if_exist_loop0_loop0.body arr n i true j = ok (done true) := by
        unfold check_if_exist_loop0_loop0.body
        by_cases hjn' : j < n
        · rw [if_pos hjn', if_pos (by simp : (true : Bool) = true)]
        · rw [if_neg hjn']
      rw [hbody, bind_tc_ok]
      show (ok true : Result Bool) = _
      have : decide (true = true ∨ ∃ k < n.val, j.val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k) = true := by
        rw [decide_eq_true_eq]; exact Or.inl rfl
      rw [this]

/-- The address width is at least 32, so `2^numBits` exceeds any bound below `2^32`. -/
theorem usize_numBits_big (b : Nat) (hb : b < 2 ^ 32) :
    b < 2 ^ UScalarTy.Usize.numBits := by
  have hbits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rw [hbits]
  calc b < 2 ^ 32 := hb
    _ ≤ 2 ^ System.Platform.numBits := by
        apply Nat.pow_le_pow_right (by norm_num) System.Platform.le_numBits

/-- Characterization of the outer loop. -/
theorem outer_spec (arr : Slice Std.I64) (n : Std.Usize)
    (hnlen : n.val = arr.val.length)
    (hnbig : n.val + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (i : Std.Usize) (hi : i.val ≤ n.val) (found : Bool) :
    check_if_exist_loop0 arr n found i =
      ok (decide (found = true ∨
        ∃ (i' : Nat), i' < n.val ∧ i.val ≤ i' ∧ ∃ (j' : Nat), j' < n.val ∧
          i' ≠ j' ∧ v arr i' = 2 * v arr j')) := by
  obtain ⟨m, hm⟩ : ∃ m, i.val + m = n.val := ⟨n.val - i.val, by omega⟩
  induction m generalizing i found with
  | zero =>
    -- i.val = n.val: loop terminates immediately
    have hinot : ¬ (i < n) := by show ¬ (i.val < n.val); omega
    unfold check_if_exist_loop0
    rw [loop_one_step]
    simp only []
    have hbody : check_if_exist_loop0.body arr n found i = ok (done found) := by
      unfold check_if_exist_loop0.body
      rw [if_neg hinot]
    rw [hbody, bind_tc_ok]
    show (ok found : Result Bool) = _
    have hdec : decide (found = true ∨
        ∃ (i' : Nat), i' < n.val ∧ i.val ≤ i' ∧ ∃ (j' : Nat), j' < n.val ∧
          i' ≠ j' ∧ v arr i' = 2 * v arr j') = found := by
      rcases found with _ | _
      · rw [decide_eq_false_iff_not]
        rintro ⟨i', hi', _, j', hj', _, _, _⟩; omega
      · rw [decide_eq_true_eq]; left; rfl
    rw [hdec]
  | succ m ih =>
    have hilt : i.val < n.val := by omega
    have hin : i.val < n.val := hilt
    have hilt_u : i < n := hilt
    have hi1le : (⟨i.val + 1, by omega⟩ : Std.Usize).val ≤ n.val := by
      show i.val + 1 ≤ n.val; omega
    unfold check_if_exist_loop0
    rw [loop_one_step]
    simp only []
    rcases found with _ | _
    · -- found = false
      -- inner at index i, j = 0
      have hinner := inner_spec arr n i hnlen hin hnbig hbounds (0#usize)
        (by show (0:Nat) ≤ n.val; omega) false
      have hbody : check_if_exist_loop0.body arr n false i =
          ok (cont ((decide (false = true ∨
              ∃ k < n.val, (0#usize : Std.Usize).val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k)),
            (⟨i.val + 1, by omega⟩ : Std.Usize))) := by
        unfold check_if_exist_loop0.body
        rw [if_pos hilt_u, if_neg (by simp : ¬ (false = true))]
        rw [show (0#usize : Std.Usize) = (⟨0, by omega⟩ : Std.Usize) from rfl] at hinner ⊢
        rw [hinner]
        simp only [bind_ok]
        rw [usize_add_one i (by
          have : i.val + 1 ≤ n.val := by omega
          omega)]
        simp only [bind_ok]
      rw [hbody, bind_tc_ok]
      simp only []
      -- now goal: loop body' (F, ⟨i+1⟩) = ok (decide (false ∨ ∃ i'≥i ...))
      have hidx : (⟨i.val + 1, by omega⟩ : Std.Usize).val + m = n.val := by
        show i.val + 1 + m = n.val; omega
      have hrec := ih (i := (⟨i.val + 1, by omega⟩ : Std.Usize)) hi1le
        (decide (false = true ∨
          ∃ k < n.val, (0#usize : Std.Usize).val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k)) hidx
      have heqloop : (Aeneas.Std.loop
            (fun (f, i1) => check_if_exist_loop0.body arr n f i1)
            ((decide (false = true ∨
                ∃ k < n.val, (0#usize : Std.Usize).val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k),
              (⟨i.val + 1, by omega⟩ : Std.Usize)))
            = check_if_exist_loop0 arr n (decide (false = true ∨
                ∃ k < n.val, (0#usize : Std.Usize).val ≤ k ∧ i.val ≠ k ∧ v arr i.val = 2 * v arr k))
              (⟨i.val + 1, by omega⟩ : Std.Usize)) := rfl
      rw [heqloop, hrec]
      congr 1
      apply Bool.decide_congr
      constructor
      · -- P → Q : P has `decide(inner)=true` or pair at i' ≥ i+1
        intro hP
        rcases hP with hT | ⟨i', hi', hge, j', hj', hne, hv⟩
        · -- inner-pred holds: pair at index i
          right
          rw [decide_eq_true_eq] at hT
          rcases hT with hbad | ⟨k, hk, _h0, hik, hvk⟩
          · exact absurd hbad (by decide)
          exact ⟨i.val, hilt, le_refl _, k, hk, hik, hvk⟩
        · right
          exact ⟨i', hi', by omega, j', hj', hne, hv⟩
      · -- Q → P : Q has `false=true` (absurd) or pair at i' ≥ i
        rintro (hT | ⟨i', hi', hge, j', hj', hne, hv⟩)
        · exact absurd hT (by decide)
        · rcases Nat.lt_or_ge i.val i' with h | h
          · right
            exact ⟨i', hi', by omega, j', hj', hne, hv⟩
          · -- i' = i: pair at index i ⇒ inner-pred holds
            have hieq : i' = i.val := by omega
            left
            rw [decide_eq_true_eq]
            right
            exact ⟨j', hj', Nat.zero_le _, hieq ▸ hne, hieq ▸ hv⟩
    · -- found = true: terminates immediately
      have hbody : check_if_exist_loop0.body arr n true i = ok (done true) := by
        unfold check_if_exist_loop0.body
        by_cases hinot : i < n
        · rw [if_pos hinot, if_pos (by simp : (true : Bool) = true)]
        · rw [if_neg hinot]
      rw [hbody, bind_tc_ok]
      show (ok true : Result Bool) = _
      have : decide (true = true ∨
          ∃ (i' : Nat), i' < n.val ∧ i.val ≤ i' ∧ ∃ (j' : Nat), j' < n.val ∧
            i' ≠ j' ∧ v arr i' = 2 * v arr j') = true := by
        rw [decide_eq_true_eq]; exact Or.inl rfl
      rw [this]

/-- Top-level characterization: `check_if_exist arr` returns `true` iff there is a
    pair of distinct indices `i, j` with `arr[i] = 2 * arr[j]`. -/
theorem check_if_exist_eq_true_iff (arr : Slice Std.I64)
    (hnbig : arr.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true ↔
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  unfold check_if_exist
  have hlen : (Slice.len arr).val = arr.val.length := len_val arr
  rw [outer_spec arr (Slice.len arr) hlen hnbig hbounds 0#usize
      (by show (0:Nat) ≤ (Slice.len arr).val; omega) false]
  constructor
  · intro h
    -- h : ok (decide (false=true ∨ ∃ ...)) = ok true
    have hd : decide (false = true ∨
        ∃ (i' : Nat), i' < (Slice.len arr).val ∧ (0#usize : Std.Usize).val ≤ i' ∧
          ∃ (j' : Nat), j' < (Slice.len arr).val ∧ i' ≠ j' ∧ v arr i' = 2 * v arr j') = true := by
      have := Result.ok.injEq .. ▸ h
      exact this
    rw [decide_eq_true_eq] at hd
    rcases hd with hbad | ⟨i', hi', _h0, j', hj', hne, hv⟩
    · exact absurd hbad (by decide)
    · rw [v_eq arr i' hi', v_eq arr j' hj'] at hv
      exact ⟨i', hi', j', hj', hne, hv⟩
  · intro ⟨i, hi, j, hj, hne, hv⟩
    have hd : decide (false = true ∨
        ∃ (i' : Nat), i' < (Slice.len arr).val ∧ (0#usize : Std.Usize).val ≤ i' ∧
          ∃ (j' : Nat), j' < (Slice.len arr).val ∧ i' ≠ j' ∧ v arr i' = 2 * v arr j') = true := by
      rw [decide_eq_true_eq]
      right
      exact ⟨i, hi, Nat.zero_le _, j, hj, hne, by rw [v_eq arr i hi, v_eq arr j hj]; exact hv⟩
    rw [hd]

end CheckIfExistChar

end -- Aegis.CheckIfExist.Char

/-!
# Specifications of `Aegis.CheckIfExist.check_if_exist`

LeetCode problem `check-if-n-and-its-double-exist`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.CheckIfExist

namespace AegisSpec.CheckIfExist

def contents (arr : Slice Std.I64) : List ℤ := arr.val.map (fun x => x.val)

def HasDoublePair (arr : Slice Std.I64) : Prop :=
  ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
    i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val

def IsPermIndex (n : Nat) (p : Nat → Nat) : Prop :=
  (∀ k, k < n → p k < n) ∧
    (∀ k₁ k₂, k₁ < n → k₂ < n → p k₁ = p k₂ → k₁ = k₂)

def permutedContents (arr : Slice Std.I64) (p : Nat → Nat)
    (hp : ∀ k, k < arr.val.length → p k < arr.val.length) : List ℤ :=
  List.ofFn (fun k : Fin arr.val.length => (arr.val[p k.1]'(hp k.1 k.2)).val)

/-- Whenever check_if_exist returns a result r, r = true if and only if there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, and arr[i] = 2 * arr[j] as mathematical integers. If no such pair of indices exists, then r = false.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_1 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r) :
    (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (r : Bool) (hr : check_if_exist arr = ok r), (r = true ↔ HasDoublePair arr) ∧ (¬ HasDoublePair arr → r = false)) := by
  sorry

/-- For every arr satisfying the preconditions, the call check_if_exist arr returns a Bool result r and does not fail, panic, go out of bounds, or overflow.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_2 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    ∃ (r : Bool), check_if_exist arr = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), ∃ (r : Bool), check_if_exist arr = ok r) := by
  sorry

/-- Whenever check_if_exist returns true, there exist indices i and j such that 0 <= i < len(arr), 0 <= j < len(arr), i != j, arr[i] is even, arr[j] = arr[i] / 2 using exact integer division, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_3 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (i : Nat) (hi : i < arr.val.length) (j : Nat) (hj : j < arr.val.length),
        i ≠ j ∧ 2 ∣ (arr.val[i]'hi).val ∧
          (arr.val[j]'hj).val = (arr.val[i]'hi).val / 2 ∧
          (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- Whenever check_if_exist returns true, there exists an index j with 0 <= j < len(arr) such that -500 <= arr[j] <= 500 and there exists an index i with 0 <= i < len(arr), i != j, and arr[i] = 2 * arr[j].
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_4 (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000) :
    check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (arr : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000), check_if_exist arr = ok true →
      ∃ (j : Nat) (hj : j < arr.val.length),
        -500 ≤ (arr.val[j]'hj).val ∧ (arr.val[j]'hj).val ≤ 500 ∧
          ∃ (i : Nat) (hi : i < arr.val.length),
            i ≠ j ∧ (arr.val[i]'hi).val = 2 * (arr.val[j]'hj).val) := by
  sorry

/-- For every bijection p from {0, ..., len(arr)-1} to itself, let arr_p be the slice of length len(arr) defined by arr_p[k] = arr[p(k)] for every k with 0 <= k < len(arr). Then check_if_exist arr_p returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_5 (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1) :
    ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (arr arrp : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (p : Nat → Nat) (hp : IsPermIndex arr.val.length p)
    (harrp : contents arrp = permutedContents arr p hp.1), ∀ (r : Bool), check_if_exist arr = ok r ↔ check_if_exist arrp = ok r) := by
  sorry

/-- Let neg be the slice of length len(arr) defined by neg[k] = -arr[k] for every k with 0 <= k < len(arr). Then check_if_exist neg returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_6 (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)) :
    ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (arr neg : Slice Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hneg : contents neg = (contents arr).map (fun z => -z)), ∀ (r : Bool), check_if_exist neg = ok r ↔ check_if_exist arr = ok r) := by
  sorry

/-- For every integer c with c >= 1 such that -1000 <= c * arr[k] <= 1000 for every k with 0 <= k < len(arr), let scaled_c be the slice defined by scaled_c[k] = c * arr[k]. Then check_if_exist scaled_c returns the same Bool result as check_if_exist arr.
  Preconditions: len(arr) >= 2 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_7 (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)) :
    ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (arr scaled : Slice Std.I64) (c : ℤ)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hc : 1 ≤ c)
    (hfactor : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ c * (arr.val[k]'hk).val ∧ c * (arr.val[k]'hk).val ≤ 1000)
    (hscaled : contents scaled = (contents arr).map (fun z => c * z)), ∀ (r : Bool), check_if_exist scaled = ok r ↔ check_if_exist arr = ok r) := by
  sorry

/-- For every integer x with -1000 <= x <= 1000, let arr' be the slice of length len(arr)+1 obtained by appending x to arr. If check_if_exist arr returns true, then check_if_exist arr' returns true.
  Preconditions: len(arr) >= 2, len(arr) < 500, and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_8 (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]) :
    check_if_exist arr = ok true → check_if_exist arr' = ok true := by
  intro harr
  -- length of `arr'`
  have hlen_eq : arr'.val.length = arr.val.length + 1 := by
    rw [harr']; simp
  -- bounds on `arr`
  have hbound_arr : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000 := hbounds
  -- address-width bound for slices whose length is `< 500`
  have hbig_arr : arr.val.length + 1 < 2 ^ UScalarTy.Usize.numBits :=
    CheckIfExistChar.usize_numBits_big _ (by omega)
  have hbig_arr' : arr'.val.length + 1 < 2 ^ UScalarTy.Usize.numBits := by
    rw [hlen_eq]
    exact CheckIfExistChar.usize_numBits_big _ (by omega)
  -- characterize `check_if_exist arr`
  obtain ⟨i, hi, j, hj, hne, hv⟩ :=
    (CheckIfExistChar.check_if_exist_eq_true_iff arr hbig_arr hbound_arr).mp harr
  -- element equalities transferring indices from `arr` to `arr'`
  have hei : ∀ (a : Nat) (ha : a < arr.val.length) (ha' : a < arr'.val.length),
      arr'.val[a]'ha' = arr.val[a]'ha := by
    intro a ha ha'
    have : arr'.val[a]'ha' = (arr.val ++ [x])[a]'(by rw [← harr']; exact ha') := by
      congr 1
    rw [this, List.getElem_append_left ha]
  have hejlast : arr'.val[arr.val.length]'(by rw [hlen_eq]; omega) = x := by
    have hcong : arr'.val[arr.val.length]'(by rw [hlen_eq]; omega)
        = (arr.val ++ [x])[arr.val.length]'(by simp [hlen_eq]) := by
      congr 1
    rw [hcong, List.getElem_append_right (le_refl _)]
    simp
  -- bounds on `arr'`
  have hbound_arr' : ∀ (k : Nat) (hk : k < arr'.val.length),
      -1000 ≤ (arr'.val[k]'hk).val ∧ (arr'.val[k]'hk).val ≤ 1000 := by
    intro k hk
    rcases Nat.lt_or_ge k arr.val.length with hlt | hge
    · -- index lies in the original part
      rw [hei k hlt hk]; exact hbounds k hlt
    · -- k is the appended element
      have hkeq : k = arr.val.length := by omega
      subst hkeq
      rw [hejlast]; exact hx
  -- the same pair of indices works in `arr'`
  have hi' : i < arr'.val.length := by rw [hlen_eq]; omega
  have hj' : j < arr'.val.length := by rw [hlen_eq]; omega
  have hpair : ∃ (i : Nat) (hi : i < arr'.val.length) (j : Nat) (hj : j < arr'.val.length),
      i ≠ j ∧ (arr'.val[i]'hi).val = 2 * (arr'.val[j]'hj).val := by
    refine ⟨i, hi', j, hj', hne, ?_⟩
    rw [hei i hi hi', hei j hj hj']; exact hv
  exact (CheckIfExistChar.check_if_exist_eq_true_iff arr' hbig_arr' hbound_arr').mpr hpair

theorem spec_8_neg :
    ¬ (∀ (arr arr' : Slice Std.I64) (x : Std.I64)
    (hlen_lo : 2 ≤ arr.val.length) (hlen_hi : arr.val.length < 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (hx : -1000 ≤ x.val ∧ x.val ≤ 1000)
    (harr' : arr'.val = arr.val ++ [x]), check_if_exist arr = ok true → check_if_exist arr' = ok true) := by
  sorry

/-- For every index k with 0 <= k < len(arr), let arr_k be the slice of length len(arr)-1 obtained by deleting the element at position k. If check_if_exist arr returns false, then check_if_exist arr_k returns false.
  Preconditions: len(arr) >= 3 and len(arr) <= 500 and for every k with 0 <= k < len(arr), -1000 <= arr[k] <= 1000. -/
theorem spec_9 (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)) :
    check_if_exist arr = ok false → check_if_exist arrk = ok false := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (arr arrk : Slice Std.I64)
    (hlen_lo : 3 ≤ arr.val.length) (hlen_hi : arr.val.length ≤ 500)
    (hbounds : ∀ (k : Nat) (hk : k < arr.val.length),
      -1000 ≤ (arr.val[k]'hk).val ∧ (arr.val[k]'hk).val ≤ 1000)
    (k : Nat) (hk : k < arr.val.length)
    (harrk : arrk.val = arr.val.take k ++ arr.val.drop (k + 1)), check_if_exist arr = ok false → check_if_exist arrk = ok false) := by
  sorry

end AegisSpec.CheckIfExist
