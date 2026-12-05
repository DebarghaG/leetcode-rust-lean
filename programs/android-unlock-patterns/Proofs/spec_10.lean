import Aegis.NumberOfPatterns.Code.Funs

/-
Proof of `spec_10` (android-unlock-patterns).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfPatterns.LoopHelpers

/-!
Helper lemmas for `Aegis.NumberOfPatterns.number_of_patterns_loop`.
-/

open Aeneas Aeneas.Std Result Aegis.NumberOfPatterns

namespace Aegis.NumberOfPatterns

/-- The constant added at level `k` (keyed on the integer value of `k`). -/
def constAtN (k : ℤ) : ℤ :=
  if k = 1 then 9 else if k = 2 then 56 else if k = 3 then 320 else if k = 4 then 1624
  else if k = 5 then 7152 else if k = 6 then 26016 else if k = 7 then 72912
  else if k = 8 then 140704 else if k = 9 then 140704 else 0

/-- Cumulative sum of the loop constants from level `k` up to level 9. -/
def sumFromN (k : ℤ) : ℤ :=
  if k = 1 then 389497 else if k = 2 then 389488 else if k = 3 then 389432
  else if k = 4 then 389112 else if k = 5 then 387488 else if k = 6 then 380336
  else if k = 7 then 354320 else if k = 8 then 281408 else if k = 9 then 140704 else 0

theorem constAtN_nonneg (k : ℤ) : 0 ≤ constAtN k := by
  unfold constAtN
  split_ifs <;> norm_num

theorem sumFromN_succ (k : ℤ) (hk1 : (1 : ℤ) ≤ k) (hk9 : k ≤ 9) :
    sumFromN k = constAtN k + sumFromN (k + 1) := by
  have hcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases hcase with h | h | h | h | h | h | h | h | h <;> subst h <;>
    (unfold sumFromN constAtN; norm_num)

/-- One unfolding of the well-founded loop. -/
theorem loop_step (total k upper : Std.I64) :
    number_of_patterns_loop total k upper
      = (number_of_patterns_loop.body upper total k) >>=
          (fun r => match r with
            | ControlFlow.cont a => number_of_patterns_loop a.1 a.2 upper
            | ControlFlow.done a => ok a) := by
  rw [number_of_patterns_loop]
  rw [Aeneas.Std.loop.eq_1]
  congr 1
  funext r
  rcases r with ⟨t, k⟩ | t
  · rfl
  · rfl

/-- The integer value of `ofIntCore x h` is `x` when `0 ≤ x < 2^63`. -/
theorem ofIntCore_val (x : ℤ) (h0 : 0 ≤ x) (hb : x < 2^(64-1)) :
    (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) x
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith, hb⟩).val = x := by
  show (((BitVec.ofFin ⟨(x % 2 ^ IScalarTy.I64.numBits).toNat, _⟩ : BitVec 64)).toInt) = x
  rw [BitVec.toInt_ofFin]
  have hmod : x % (2:ℤ) ^ 64 = x := Int.emod_eq_of_lt h0 (by
    have : (2:ℤ)^(64-1) < 2^64 := by
      apply pow_lt_pow_right₀ (by norm_num) (by norm_num)
    linarith)
  have hnumbits : IScalarTy.I64.numBits = 64 := rfl
  show ((((x % (2:ℤ) ^ IScalarTy.I64.numBits).toNat : ℤ)).bmod (2 ^ 64) = x)
  rw [hnumbits, hmod]
  rw [Int.toNat_of_nonneg h0]
  apply Int.bmod_eq_of_le
  · have : (0:ℤ) ≤ (↑(2^64) : ℤ) / 2 := by positivity
    push_cast
    linarith
  · have hlt : (2:ℤ)^(64-1) < 2^64 := by
      apply pow_lt_pow_right₀ (by norm_num) (by norm_num)
    push_cast
    norm_num at hb ⊢
    linarith

/-- Fallible scalar addition on I64, when the sum is in range, equals `ok` of the sum. -/
theorem add_eq_ok (a b : Std.I64) (h0 : -(2^(64-1):ℤ) ≤ a.val + b.val) (hb : a.val + b.val < 2^(64-1)) :
    (a + b : Result Std.I64) = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (a.val + b.val) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
          by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩) := by
  show Aeneas.Std.IScalar.add a b = _
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hcb : decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ (a.val + b.val) ∧
      (a.val + b.val) < 2 ^ (IScalarTy.I64.numBits - 1)) = true := by
    rw [decide_eq_true_eq]
    have h : IScalarTy.I64.numBits = 64 := rfl
    rw [h]
    refine ⟨by linarith, by linarith⟩
  simp only [hcb, dite_eq_left]
  rfl

/-- Injectivity of I64 via its integer value. -/
theorem i64_eq_of_val_eq (x y : Std.I64) (h : x.val = y.val) : x = y :=
  IScalar.val_eq_imp x y h

example : (9#i64 : Std.I64).val = 9 := by rfl

/-- If a result is `ok`, a subsequent bind simplifies. -/
theorem bind_ok (v : Std.I64) (f : Std.I64 → Result (ControlFlow (Std.I64 × Std.I64) Std.I64)) :
    (ok v) >>= f = f v := bind_tc_ok v f

/-- Collapse two nested `ok`-binds on `cont`. -/
theorem cont_bind_eq (a b : Std.I64) :
    (((ok a : Result Std.I64) >>= fun t =>
        (ok b : Result Std.I64) >>= fun k =>
          (ok (ControlFlow.cont (t, k)) :
            Result (ControlFlow (Std.I64 × Std.I64) Std.I64))))
      = ok (ControlFlow.cont (a, b)) :=
  (bind_tc_ok _ _).trans (bind_tc_ok _ _)

/-- The body, when `k ≤ upper` and `1 ≤ k.val ≤ 9`, produces `cont` with the right
    accumulator value. -/
theorem body_step (total k upper : Std.I64) (hk1 : (1 : ℤ) ≤ k.val) (hk9 : k.val ≤ 9)
    (hku : k ≤ upper) (ht0 : 0 ≤ total.val)
    (htb : total.val + 140704 < 2^(64-1)) :
    ∃ t' k1 : Std.I64, t'.val = total.val + constAtN k.val ∧ k1.val = k.val + 1 ∧
      number_of_patterns_loop.body upper total k = ok (ControlFlow.cont (t', k1)) := by
  -- disjunction on the value of k
  have hval : k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨
      k.val = 7 ∨ k.val = 8 ∨ k.val = 9 := by omega
  -- literal facts
  have e1 : ((1#i64 : Std.I64)).val = 1 := by rfl
  have e2 : ((2#i64 : Std.I64)).val = 2 := by rfl
  have e3 : ((3#i64 : Std.I64)).val = 3 := by rfl
  have e4 : ((4#i64 : Std.I64)).val = 4 := by rfl
  have e5 : ((5#i64 : Std.I64)).val = 5 := by rfl
  have e6 : ((6#i64 : Std.I64)).val = 6 := by rfl
  have e7 : ((7#i64 : Std.I64)).val = 7 := by rfl
  have e8 : ((8#i64 : Std.I64)).val = 8 := by rfl
  have e9 : ((9#i64 : Std.I64)).val = 9 := by rfl
  have hcase : k = 1#i64 ∨ k = 2#i64 ∨ k = 3#i64 ∨ k = 4#i64 ∨ k = 5#i64 ∨ k = 6#i64 ∨
      k = 7#i64 ∨ k = 8#i64 ∨ k = 9#i64 := by
    rcases hval with h | h | h | h | h | h | h | h | h
    · exact Or.inl (i64_eq_of_val_eq k _ (by rw [e1, h]))
    · exact Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e2, h])))
    · exact Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e3, h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e4, h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e5, h]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e6, h])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e7, h]))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (i64_eq_of_val_eq k _ (by rw [e8, h])))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (i64_eq_of_val_eq k _ (by rw [e9, h])))))))))
  rcases hcase with h | h | h | h | h | h | h | h | h <;> subst h
  · -- k = 1
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (1#i64 : Std.I64) = 1#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (9#i64).val := by
      have h9 : (9#i64 : Std.I64).val = 9 := by rfl
      rw [h9]; linarith [ht0]
    have hb0 : total.val + (9#i64).val < 2^(64-1) := by
      have h9 : (9#i64 : Std.I64).val = 9 := by rfl
      rw [h9]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 9) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 2
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 9 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 2 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (9#i64) b0 hb0, add_eq_ok (1#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 2
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (2#i64 : Std.I64) = 2#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (56#i64).val := by
      have h56 : (56#i64 : Std.I64).val = 56 := by rfl
      rw [h56]; linarith [ht0]
    have hb0 : total.val + (56#i64).val < 2^(64-1) := by
      have h56 : (56#i64 : Std.I64).val = 56 := by rfl
      rw [h56]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 56) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 3
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 56 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 3 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (56#i64) b0 hb0, add_eq_ok (2#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 3
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (3#i64 : Std.I64) = 3#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (320#i64).val := by
      have h320 : (320#i64 : Std.I64).val = 320 := by rfl
      rw [h320]; linarith [ht0]
    have hb0 : total.val + (320#i64).val < 2^(64-1) := by
      have h320 : (320#i64 : Std.I64).val = 320 := by rfl
      rw [h320]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 320) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 4
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 320 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 4 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (320#i64) b0 hb0, add_eq_ok (3#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 4
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (4#i64 : Std.I64) = 4#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (1624#i64).val := by
      have h1624 : (1624#i64 : Std.I64).val = 1624 := by rfl
      rw [h1624]; linarith [ht0]
    have hb0 : total.val + (1624#i64).val < 2^(64-1) := by
      have h1624 : (1624#i64 : Std.I64).val = 1624 := by rfl
      rw [h1624]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 1624) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 5
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 1624 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 5 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (1624#i64) b0 hb0, add_eq_ok (4#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 5
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (5#i64 : Std.I64) = 5#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (7152#i64).val := by
      have h7152 : (7152#i64 : Std.I64).val = 7152 := by rfl
      rw [h7152]; linarith [ht0]
    have hb0 : total.val + (7152#i64).val < 2^(64-1) := by
      have h7152 : (7152#i64 : Std.I64).val = 7152 := by rfl
      rw [h7152]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 7152) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 6
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 7152 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 6 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (7152#i64) b0 hb0, add_eq_ok (5#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 6
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (6#i64 : Std.I64) = 6#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (26016#i64).val := by
      have h26016 : (26016#i64 : Std.I64).val = 26016 := by rfl
      rw [h26016]; linarith [ht0]
    have hb0 : total.val + (26016#i64).val < 2^(64-1) := by
      have h26016 : (26016#i64 : Std.I64).val = 26016 := by rfl
      rw [h26016]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 26016) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 7
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 26016 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 7 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (26016#i64) b0 hb0, add_eq_ok (6#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 7
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (7#i64 : Std.I64) = 7#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (72912#i64).val := by
      have h72912 : (72912#i64 : Std.I64).val = 72912 := by rfl
      rw [h72912]; linarith [ht0]
    have hb0 : total.val + (72912#i64).val < 2^(64-1) := by
      have h72912 : (72912#i64 : Std.I64).val = 72912 := by rfl
      rw [h72912]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 72912) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 8
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 72912 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 8 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (72912#i64) b0 hb0, add_eq_ok (7#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 8
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (8#i64 : Std.I64) = 8#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (140704#i64).val := by
      have h140704 : (140704#i64 : Std.I64).val = 140704 := by rfl
      rw [h140704]; linarith [ht0]
    have hb0 : total.val + (140704#i64).val < 2^(64-1) := by
      have h140704 : (140704#i64 : Std.I64).val = 140704 := by rfl
      rw [h140704]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 140704) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 9
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 140704 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 9 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (140704#i64) b0 hb0, add_eq_ok (8#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _
  · -- k = 9
    unfold number_of_patterns_loop.body
    rw [if_pos hku, if_pos (rfl : (9#i64 : Std.I64) = 9#i64)]
    norm_num
    have b0 : -(2^(64-1):ℤ) ≤ total.val + (140704#i64).val := by
      have h140704 : (140704#i64 : Std.I64).val = 140704 := by rfl
      rw [h140704]; linarith [ht0]
    have hb0 : total.val + (140704#i64).val < 2^(64-1) := by
      have h140704 : (140704#i64 : Std.I64).val = 140704 := by rfl
      rw [h140704]; linarith
    set t' : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
        (total.val + 140704) ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; linarith⟩
      with ht'def
    set k1 : Std.I64 := Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) 10
        ⟨by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num,
            by have h : IScalarTy.I64.numBits = 64 := rfl; rw [h]; norm_num⟩
      with hk1def
    have ht'val : t'.val = total.val + 140704 := by
      rw [ht'def]; exact ofIntCore_val _ (by linarith) (by linarith)
    have k1val : k1.val = 10 := by
      rw [hk1def]; exact ofIntCore_val _ (by norm_num) (by norm_num)
    refine ⟨t', ?_, k1, ?_, ?_⟩
    · rw [ht'val]; unfold constAtN; norm_num
    · rw [k1val]
    · rw [add_eq_ok total (140704#i64) b0 hb0, add_eq_ok (9#i64) (1#i64) (by norm_num) (by norm_num)]
      exact cont_bind_eq _ _

theorem sumFromN_ge (k : ℤ) (hk1 : (1 : ℤ) ≤ k) (hk9 : k ≤ 9) :
    (140704 : ℤ) ≤ sumFromN k := by
  have hcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases hcase with h | h | h | h | h | h | h | h | h <;> subst h <;>
    (unfold sumFromN; norm_num)

/-- When `k > upper`, the body terminates immediately. -/
theorem loop_base (total k upper : Std.I64) (hku : ¬ k ≤ upper) :
    number_of_patterns_loop total k upper = ok total := by
  rw [loop_step]
  unfold number_of_patterns_loop.body
  rw [if_neg hku, bind_tc_ok]

/-- The loop accumulator is monotone: starting from any `total` with a nonnegative
    value and the invariant `total + sumFromN k < 2^63`, the final result `r` satisfies
    `total ≤ r`. -/
theorem loop_ge (N : ℕ) : ∀ (total k upper r : Std.I64),
    (upper.val - k.val).toNat = N →
    1 ≤ k.val → k.val ≤ 9 → upper.val ≤ 9 → 0 ≤ total.val →
    total.val + sumFromN k.val < 2^(64-1) →
    number_of_patterns_loop total k upper = ok r →
    total.val ≤ r.val := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro total k upper r hN hk1 hk9 hupper ht0 hinv hloop
    by_cases hku : k ≤ upper
    · -- step case
      have hkuval : k.val ≤ upper.val := hku
      have htb : total.val + 140704 < 2^(64-1) := by
        have := sumFromN_ge k.val hk1 hk9
        linarith
      obtain ⟨t', k1, ht'v, hk1v, hbody⟩ :=
        body_step total k upper hk1 hk9 hku ht0 htb
      rw [loop_step, hbody, bind_tc_ok] at hloop
      -- hloop : number_of_patterns_loop t'.val k1.val upper = ok r
      have ht0' : 0 ≤ t'.val := by rw [ht'v]; have := constAtN_nonneg k.val; linarith
      have hle : total.val ≤ t'.val := by
        rw [ht'v]; have := constAtN_nonneg k.val; linarith
      by_cases hk1u : k1 ≤ upper
      · -- continue recursing: k1 ≤ upper ≤ 9
        have hk1le9 : k1.val ≤ 9 := le_trans hk1u hupper
        have hinv' : t'.val + sumFromN k1.val < 2^(64-1) := by
          rw [ht'v, hk1v]
          have hsucc : sumFromN k.val = constAtN k.val + sumFromN (k.val + 1) :=
            sumFromN_succ k.val hk1 hk9
          have hval : (total.val + constAtN k.val) + sumFromN (k.val + 1)
              = total.val + sumFromN k.val := by rw [hsucc]; ring
          rw [hval]; exact hinv
        have hk1val : k1.val ≤ upper.val := hk1u
        have hN' : (upper.val - k1.val).toNat < N := by
          rw [hk1v, ← hN]; omega
        have hk1' : (1 : ℤ) ≤ k1.val := by rw [hk1v]; omega
        have hrec := ih (upper.val - k1.val).toNat hN' t' k1 upper r rfl hk1' hk1le9 hupper ht0' hinv' hloop
        linarith
      · -- k1 > upper: next iteration is base, so r = t'
        have hbase := loop_base t' k1 upper hk1u
        have hloop' : number_of_patterns_loop t' k1 upper = ok r := hloop
        rw [hbase] at hloop'
        have heq : t' = r := by simpa using hloop'
        rw [heq] at hle; exact hle
    · -- base case
      rw [loop_base total k upper hku] at hloop
      have heq : total = r := by simpa using hloop
      rw [heq]

end Aegis.NumberOfPatterns

end -- Aegis.NumberOfPatterns.LoopHelpers

/-!
# Specifications of `Aegis.NumberOfPatterns.number_of_patterns`

LeetCode problem `android-unlock-patterns`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.NumberOfPatterns (number_of_patterns)

namespace AegisSpec.NumberOfPatterns

open Aegis.NumberOfPatterns

def IsDot (d : Int) : Prop := 1 ≤ d ∧ d ≤ 9

def row (d : Int) : Int := (d - 1) / 3

def col (d : Int) : Int := (d - 1) % 3

def Blocking (a b c : Int) : Prop :=
  IsDot c ∧ c ≠ a ∧ c ≠ b ∧ 2 * row c = row a + row b ∧ 2 * col c = col a + col b

def ValidPattern (P : List Int) : Prop :=
  1 ≤ P.length ∧ P.length ≤ 9 ∧ (∀ d ∈ P, IsDot d) ∧ P.Nodup ∧
    ∀ (i : Nat) (h : i + 1 < P.length) (c : Int),
      Blocking (P[i]'(Nat.lt_trans (Nat.lt_succ_self i) h)) (P[i+1]'h) c → c ∈ P.take i

def dotListsUpTo (K : Nat) : Finset (List Int) :=
  (Finset.range (K + 1)).biUnion fun k =>
    Finset.univ.image fun f : Fin k → Fin 9 => List.ofFn fun i => ((f i).val : Int) + 1

def allPatterns : Finset (List Int) := dotListsUpTo 9

noncomputable def validPatternCount (m n : Int) : Nat := by
  classical
  exact (allPatterns.filter fun P =>
    ValidPattern P ∧ m ≤ (P.length : Int) ∧ (P.length : Int) ≤ n).card

noncomputable def validPatternCountExact (k : Int) : Nat := by
  classical
  exact (allPatterns.filter fun P => ValidPattern P ∧ (P.length : Int) = k).card

def intIcc (m n : Int) : Finset Int :=
  (Finset.range (n - m + 1).toNat).image fun i : Nat => m + (i : Int)

/-- Define the dots as 1,...,9 in row-major order on the 3x3 grid (1,2,3 top row; 4,5,6 middle row; 7,8,9 bottom row). For a dot d let row(d)=floor((d-1)/3) and col(d)=(d-1) mod 3. For distinct dots a,b, say that c is a blocking dot between a and b iff c is a dot distinct from a,b with row(c)=(row(a)+row(b))/2 and col(c)=(col(a)+col(b))/2; equivalently, c is the unique grid dot at the midpoint of the segment from a to b, and there is no such c when either average is not an integer. Call a list P of dots a valid pattern iff (i) 1 <= len(P) <= 9, (ii) all entries of P are distinct, and (iii) for every i with 0 <= i < len(P)-1, if there is a blocking dot c between P[i] and P[i+1], then c occurs among P[0],...,P[i-1] (i.e. it appeared earlier in the sequence). Then the function returns a result r with r equal to the number of valid patterns P such that m <= len(P) <= n. If m > n, the interval is empty and r = 0.
  Preconditions: m and n are integers with 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_1 (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9) :
    ∃ r, number_of_patterns m n = ok r ∧
      r.val = (validPatternCount m.val n.val : Int) ∧
      (n.val < m.val → r.val = 0) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9), ∃ r, number_of_patterns m n = ok r ∧
      r.val = (validPatternCount m.val n.val : Int) ∧
      (n.val < m.val → r.val = 0)) := by
  sorry

/-- For every such m and n, the function returns a result r and does not fail (no overflow, panic, or out-of-bounds).
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_2 (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9) :
    ∃ r, number_of_patterns m n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (m n : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9), ∃ r, number_of_patterns m n = ok r) := by
  sorry

/-- Whenever the function returns a result r, 0 <= r.
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_3 (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r) :
    0 ≤ r.val := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r), 0 ≤ r.val) := by
  sorry

/-- Whenever the function returns a result r, r <= 389497.
  Preconditions: 1 <= m <= 9 and 1 <= n <= 9. -/
theorem spec_4 (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r) :
    r.val ≤ 389497 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (m n r : Std.I64) (hm_lo : 1 ≤ m.val) (hm_hi : m.val ≤ 9)
    (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns m n = ok r), r.val ≤ 389497) := by
  sorry

/-- For every such k, if the function returns a result r, then r equals the number of valid patterns of length exactly k. In particular, the exact-length counts are: k=1 gives 9, k=2 gives 56, k=3 gives 320, k=4 gives 1624, k=5 gives 7152, k=6 gives 26016, k=7 gives 72912, k=8 gives 140704, and k=9 gives 140704.
  Preconditions: 1 <= k <= 9, m = k, and n = k. -/
theorem spec_5 (k r : Std.I64) (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ 9)
    (h : number_of_patterns k k = ok r) :
    r.val = (validPatternCountExact k.val : Int) ∧
      (k.val = 1 → r.val = 9) ∧ (k.val = 2 → r.val = 56) ∧
      (k.val = 3 → r.val = 320) ∧ (k.val = 4 → r.val = 1624) ∧
      (k.val = 5 → r.val = 7152) ∧ (k.val = 6 → r.val = 26016) ∧
      (k.val = 7 → r.val = 72912) ∧ (k.val = 8 → r.val = 140704) ∧
      (k.val = 9 → r.val = 140704) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (k r : Std.I64) (hk_lo : 1 ≤ k.val) (hk_hi : k.val ≤ 9)
    (h : number_of_patterns k k = ok r), r.val = (validPatternCountExact k.val : Int) ∧
      (k.val = 1 → r.val = 9) ∧ (k.val = 2 → r.val = 56) ∧
      (k.val = 3 → r.val = 320) ∧ (k.val = 4 → r.val = 1624) ∧
      (k.val = 5 → r.val = 7152) ∧ (k.val = 6 → r.val = 26016) ∧
      (k.val = 7 → r.val = 72912) ∧ (k.val = 8 → r.val = 140704) ∧
      (k.val = 9 → r.val = 140704)) := by
  sorry

/-- If number_of_patterns(m,n) returns r1 and number_of_patterns(m,n+1) returns r2, then r1 <= r2.
  Preconditions: 1 <= m <= n < 9. -/
theorem spec_6 (m n n' r1 r2 : Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val < 9) (hn' : n'.val = n.val + 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m n' = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (m n n' r1 r2 : Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val < 9) (hn' : n'.val = n.val + 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m n' = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- If number_of_patterns(m,n) returns r1 and number_of_patterns(m-1,n) returns r2, then r1 <= r2.
  Preconditions: 2 <= m <= n <= 9. -/
theorem spec_7 (m m' n r1 r2 : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m' n = ok r2) :
    r1.val ≤ r2.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (m m' n r1 r2 : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (h1 : number_of_patterns m n = ok r1)
    (h2 : number_of_patterns m' n = ok r2), r1.val ≤ r2.val) := by
  sorry

/-- If number_of_patterns(1,n) returns r, number_of_patterns(1,m-1) returns a, and number_of_patterns(m,n) returns b, then r = a + b.
  Preconditions: 2 <= m <= n <= 9. -/
theorem spec_8 (m m' n r a b : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (hr : number_of_patterns (1#i64) n = ok r)
    (ha : number_of_patterns (1#i64) m' = ok a)
    (hb : number_of_patterns m n = ok b) :
    r.val = a.val + b.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (m m' n r a b : Std.I64) (hm_lo : 2 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9) (hm' : m'.val = m.val - 1)
    (hr : number_of_patterns (1#i64) n = ok r)
    (ha : number_of_patterns (1#i64) m' = ok a)
    (hb : number_of_patterns m n = ok b), r.val = a.val + b.val) := by
  sorry

/-- If number_of_patterns(m,n) returns r and number_of_patterns(k,k) returns c_k for each k with m <= k <= n, then r = c_m + c_(m+1) + ... + c_n.
  Preconditions: 1 <= m <= n <= 9. -/
theorem spec_9 (m n r : Std.I64) (c : Int → Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9)
    (hr : number_of_patterns m n = ok r)
    (hc : ∀ (k : Std.I64), m.val ≤ k.val → k.val ≤ n.val →
      number_of_patterns k k = ok (c k.val)) :
    r.val = ∑ k ∈ intIcc m.val n.val, (c k).val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (m n r : Std.I64) (c : Int → Std.I64) (hm_lo : 1 ≤ m.val)
    (hmn : m.val ≤ n.val) (hn_hi : n.val ≤ 9)
    (hr : number_of_patterns m n = ok r)
    (hc : ∀ (k : Std.I64), m.val ≤ k.val → k.val ≤ n.val →
      number_of_patterns k k = ok (c k.val)), r.val = ∑ k ∈ intIcc m.val n.val, (c k).val) := by
  sorry

/-- If number_of_patterns(1,n) returns r, then r >= 9.
  Preconditions: 1 <= n <= 9. -/
theorem spec_10 (n r : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns (1#i64) n = ok r) :
    9 ≤ r.val := by
  -- unfold `number_of_patterns`; the `if n > 9#i64` branch is `else ok n`
  have hn9 : ¬ (n > 9#i64) := by
    intro hgt
    have : (9#i64 : Std.I64).val < n.val := hgt
    simp only [show ((9#i64 : Std.I64)).val = 9 from rfl] at this
    omega
  have hloop : number_of_patterns_loop (0#i64) (1#i64) n = ok r := by
    have hdef : number_of_patterns (1#i64) n = number_of_patterns_loop (0#i64) (1#i64) n := by
      unfold number_of_patterns
      rw [if_neg hn9]
      exact bind_ok n _
    rw [hdef] at h
    exact h
  -- apply body_step at total = 0, k = 1, upper = n
  have hk1 : (1 : ℤ) ≤ (1#i64 : Std.I64).val := by norm_num
  have hk9 : ((1#i64 : Std.I64)).val ≤ 9 := by norm_num
  have hku : (1#i64 : Std.I64) ≤ n := by
    apply (IScalar.le_equiv (1#i64) n).mpr
    show (1:ℤ) ≤ n.val
    exact hn_lo
  have ht0 : (0#i64 : Std.I64).val = 0 := by rfl
  have htb : (0#i64 : Std.I64).val + 140704 < 2^(64-1) := by norm_num
  obtain ⟨t', k1, ht'v, hk1v, hbody⟩ :=
    body_step (0#i64) (1#i64) n hk1 hk9 hku (by rw [ht0]) htb
  -- rewrite the loop once
  rw [loop_step, hbody, bind_tc_ok] at hloop
  -- now hloop : number_of_patterns_loop t'.val k1.val n = ok r
  have hk1le9 : k1.val ≤ 9 := by rw [hk1v]; norm_num
  have hnupper : n.val ≤ 9 := hn_hi
  have ht0' : (0:ℤ) ≤ t'.val := by
    rw [ht'v]; unfold constAtN; norm_num
  have hk1val2 : k1.val = 2 := by rw [hk1v]; norm_num
  have hinv : t'.val + sumFromN k1.val < 2^(64-1) := by
    rw [ht'v, hk1val2]
    have hc1 : constAtN ((1#i64 : Std.I64).val) = 9 := by
      rw [show ((1#i64 : Std.I64)).val = 1 from rfl]; unfold constAtN; norm_num
    rw [hc1]
    have hsum : sumFromN (2:ℤ) = 389488 := by unfold sumFromN; norm_num
    rw [hsum]
    norm_num
  have hN : (n.val - k1.val).toNat = (n.val - (2:ℤ)).toNat := by
    rw [hk1v]; norm_num
  have hk1ge : (1 : ℤ) ≤ k1.val := by rw [hk1v]; norm_num
  have hge := loop_ge ((n.val - (2:ℤ)).toNat) t' k1 n r hN hk1ge hk1le9 hnupper ht0' hinv hloop
  -- t'.val = 0 + constAtN 1 = 9
  have ht'9 : t'.val = 9 := by
    rw [ht'v]; unfold constAtN; norm_num
  rw [ht'9] at hge
  exact hge

theorem spec_10_neg :
    ¬ (∀ (n r : Std.I64) (hn_lo : 1 ≤ n.val) (hn_hi : n.val ≤ 9)
    (h : number_of_patterns (1#i64) n = ok r), 9 ≤ r.val) := by
  sorry

/-- The function returns a result r with r = 389497.
  Preconditions: m = 1 and n = 9. -/
theorem spec_11 :
    ∃ r, number_of_patterns (1#i64) (9#i64) = ok r ∧ r.val = 389497 := by
  sorry

theorem spec_11_neg :
    ¬ (∃ r, number_of_patterns (1#i64) (9#i64) = ok r ∧ r.val = 389497) := by
  sorry

/-- The function returns a result r with r = 65.
  Preconditions: m = 1 and n = 2. -/
theorem spec_12 :
    ∃ r, number_of_patterns (1#i64) (2#i64) = ok r ∧ r.val = 65 := by
  sorry

theorem spec_12_neg :
    ¬ (∃ r, number_of_patterns (1#i64) (2#i64) = ok r ∧ r.val = 65) := by
  sorry

/-- The function returns a result r with r = 8776.
  Preconditions: m = 4 and n = 5. -/
theorem spec_13 :
    ∃ r, number_of_patterns (4#i64) (5#i64) = ok r ∧ r.val = 8776 := by
  sorry

theorem spec_13_neg :
    ¬ (∃ r, number_of_patterns (4#i64) (5#i64) = ok r ∧ r.val = 8776) := by
  sorry

/-- The function returns a result r with r = 213616.
  Preconditions: m = 7 and n = 8. -/
theorem spec_14 :
    ∃ r, number_of_patterns (7#i64) (8#i64) = ok r ∧ r.val = 213616 := by
  sorry

theorem spec_14_neg :
    ¬ (∃ r, number_of_patterns (7#i64) (8#i64) = ok r ∧ r.val = 213616) := by
  sorry

end AegisSpec.NumberOfPatterns
