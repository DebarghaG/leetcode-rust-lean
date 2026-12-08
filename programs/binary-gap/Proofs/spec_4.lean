import Aegis.BinaryGap.Code.Funs

/-
Proof of `spec_4` (binary-gap).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

open Aeneas Aeneas.Std Result Aegis.BinaryGap

namespace AegisSpec.BinaryGap

theorem result_ok_inj {α : Type u} {a b : α}
    (h : (Result.ok a : Result α) = Result.ok b) : a = b := by
  unfold Result.ok Data.Coinductive.ITree.ret Data.Coinductive.ITree.fold at h
  have h2 : Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF (E := RustEffect) (R := α))
        (Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF (E := RustEffect) (R := α))
          (Data.Coinductive.ITreeF.ret a)) =
      Data.Coinductive.CoInd.unfold (Data.Coinductive.ITreeF (E := RustEffect) (R := α))
        (Data.Coinductive.CoInd.fold (Data.Coinductive.ITreeF (E := RustEffect) (R := α))
          (Data.Coinductive.ITreeF.ret b)) := by rw [h]
  rw [Data.Coinductive.fold_unfold, Data.Coinductive.fold_unfold] at h2
  injection h2 with h3

theorem loop_unfold (m pos last best : Std.I64) :
    Aegis.BinaryGap.binary_gap_loop m pos last best =
      (Aegis.BinaryGap.binary_gap_loop.body m pos last best) >>= fun x =>
          match x with
          | ControlFlow.cont (s : Std.I64 × Std.I64 × Std.I64 × Std.I64) =>
              Aegis.BinaryGap.binary_gap_loop s.1 s.2.1 s.2.2.1 s.2.2.2
          | ControlFlow.done v => .ok v := by
  unfold Aegis.BinaryGap.binary_gap_loop
  rw [Aeneas.Std.loop.eq_def]
  dsimp only
  congr 1
  funext r
  match r with
  | ControlFlow.cont s => rfl
  | ControlFlow.done v => rfl

-- probe: reduce a % b
/-- The value inside the mod result equals the truncated modulo of the integer values. -/
theorem val_mod (a b : Std.I64) (hb : b.val ≠ 0) :
    ∃ v : Std.I64, a % b = Result.ok v ∧ v.val = a.val.tmod b.val := by
  refine ⟨(a.bv.srem b.bv#iscalar : Std.I64), ?_, ?_⟩
  · show Aeneas.Std.IScalar.rem a b = _
    rw [Aeneas.Std.IScalar.rem, if_pos (by simpa using hb)]
  · show (a.bv.srem b.bv#iscalar : Std.I64).val = a.val.tmod b.val
    have h1 : (a.bv.srem b.bv#iscalar : Std.I64).val = (a.bv.srem b.bv).toInt := rfl
    rw [h1, BitVec.toInt_srem]
    rfl

/-- The value inside the div-by-2 result equals the truncated division by two
(for nonnegative operands). -/
theorem val_div_two (a : Std.I64) (ha : 0 ≤ a.val) :
    ∃ v : Std.I64, a / 2#i64 = Result.ok v ∧ v.val = a.val.tdiv 2 := by
  have hb : (2#i64 : Std.I64).val ≠ 0 := by
    show (2 : ℤ) ≠ 0; norm_num
  refine ⟨(a.bv.sdiv (2#i64).bv#iscalar : Std.I64), ?_, ?_⟩
  · show Aeneas.Std.IScalar.div a (2#i64) = _
    rw [Aeneas.Std.IScalar.div]
    rw [if_pos (by simpa using hb)]
    rw [if_pos (by
      have h2 : ((2#i64 : Std.I64)).val ≠ -1 := by show (2 : ℤ) ≠ -1; norm_num
      simp [h2])]
  · show (a.bv.sdiv (2#i64).bv#iscalar : Std.I64).val = a.val.tdiv 2
    have h1 : (a.bv.sdiv (2#i64).bv#iscalar : Std.I64).val = (a.bv.sdiv (2#i64).bv).toInt := rfl
    rw [h1, BitVec.toInt_sdiv]
    show (a.val.tdiv 2).bmod (2 ^ 64) = a.val.tdiv 2
    have hub : a.val < 2 ^ 63 := by
      show a.bv.toInt < 2 ^ 63
      have := BitVec.toInt_lt (w := 64) (x := a.bv)
      simpa using this
    have hr0 : 0 ≤ a.val.tmod 2 := Int.tmod_nonneg 2 ha
    have hr2 : a.val.tmod 2 < 2 := Int.tmod_lt_of_pos a.val (by norm_num)
    have heq := Int.tdiv_mul_add_tmod a.val 2
    have hq : 0 ≤ a.val.tdiv 2 := by omega
    apply Int.bmod_eq_of_le
    · -- -(m/2) ≤ n, n ≥ 0 ≥ -m/2
      have hbig : -(↑(2 ^ 64) / 2) ≤ 0 := by
        have : (0 : ℤ) ≤ ↑(2 ^ 64) / 2 := by positivity
        omega
      omega
    · -- n < (m+1)/2
      omega

-- PROBE: reduce the body structure
theorem body_step (m pos last best : Std.I64) (hm : 0#i64 < m)
    (i0 m1 p1 lp1 bp1 : Std.I64)
    (hi : m % 2#i64 = Result.ok i0)
    (hm1 : m / 2#i64 = Result.ok m1)
    (hp1 : pos + 1#i64 = Result.ok p1)
    (hp : (if i0 = 1#i64 then
            (if last ≥ 0#i64 then
              (do let distance ← pos - last
                  let i1 ← if distance > best then ok distance else ok best
                  ok (pos, i1))
            else ok ((pos, best) : Std.I64 × Std.I64))
          else ok ((last, best) : Std.I64 × Std.I64)) = Result.ok (lp1, bp1)) :
    Aegis.BinaryGap.binary_gap_loop.body m pos last best =
      Result.ok (ControlFlow.cont (m1, p1, lp1, bp1)) := by
  show Aegis.BinaryGap.binary_gap_loop.body m pos last best = _
  unfold Aegis.BinaryGap.binary_gap_loop.body
  rw [if_pos hm, hi, hm1, hp1]
  simp only [bind_ok]
  rw [hp]
  exact bind_ok _ _

-- PROBE: sub value
/-- Value of a subtraction when the result is in range. -/
theorem val_sub (x y : Std.I64) (h0 : 0 ≤ x.val - y.val)
    (hhi : x.val - y.val < 2^63) :
    ∃ v : Std.I64, x - y = Result.ok v ∧ v.val = x.val - y.val := by
  have hsub : x - y = Aeneas.Std.IScalar.sub x y := rfl
  rw [hsub]
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val - y.val) = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val - y.val ∧
      x.val - y.val < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]
    apply decide_eq_true_iff.mpr
    refine ⟨?_, hhi⟩
    show -(2:ℤ) ^ (64 - 1) ≤ x.val - y.val
    have hpow : (-(2:ℤ) ^ 63) ≤ 0 := by norm_num
    have : (0:ℤ) ≤ x.val - y.val := h0
    norm_num
    omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  show (Aeneas.Std.IScalar.ofIntCore (x.val - y.val) _).val = x.val - y.val
  have hmod : (x.val - y.val) % 2 ^ 64 = x.val - y.val := by
    have h1 : (0:ℤ) ≤ x.val - y.val := by omega
    have h2 : x.val - y.val < 2 ^ 64 := by
      have : (2:ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
      omega
    exact Int.emod_eq_of_lt h1 h2
  show (Aeneas.Std.IScalar.ofIntCore (x.val - y.val) _).val = x.val - y.val
  have hmnn : (0:ℤ) ≤ x.val - y.val := h0
  have hmlt : x.val - y.val < 2 ^ 63 := hhi
  -- generalize the nat value and its proof
  set x' : ℕ := ((x.val - y.val) % 2 ^ IScalarTy.I64.numBits).toNat with hx'
  have hx'eq : (x' : ℤ) = x.val - y.val := by
    rw [hx', show IScalarTy.I64.numBits = 64 from rfl]
    rw [Int.toNat_of_nonneg (by omega), hmod]
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  dsimp only
  rw [show (x.bv.toInt - y.bv.toInt) = x.val - y.val from rfl]
  -- the bit vector is BitVec.ofFin ⟨x', h⟩
  have hx'lt : x' < 2 ^ 63 := by
    have : (x' : ℤ) < 2 ^ 63 := by rw [hx'eq]; exact hmlt
    exact_mod_cast this
  have hproof : x' < 2 ^ (64:ℕ) := by
    calc x' < 2 ^ 63 := hx'lt
      _ ≤ 2 ^ 64 := by norm_num
  have hbound : 2 * BitVec.toNat (BitVec.ofNatLT x' hproof : BitVec 64) < 2 ^ 64 := by
    rw [BitVec.toNat_ofNatLT]
    have h2 : (2:ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  show BitVec.toInt (BitVec.ofNatLT x' hproof) = x.val - y.val
  rw [BitVec.toInt_eq_toNat_of_lt hbound, BitVec.toNat_ofNatLT]
  exact hx'eq

/-- Value of an addition when the result is in range. -/
theorem val_add (x y : Std.I64) (h0 : 0 ≤ x.val + y.val)
    (hhi : x.val + y.val < 2^63) :
    ∃ v : Std.I64, x + y = Result.ok v ∧ v.val = x.val + y.val := by
  have hadd : x + y = Aeneas.Std.IScalar.add x y := rfl
  rw [hadd]
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
  have hb : Aeneas.Std.IScalar.check_bounds IScalarTy.I64 (x.val + y.val) = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x.val + y.val ∧
      x.val + y.val < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb]
    apply decide_eq_true_iff.mpr
    refine ⟨?_, hhi⟩
    show -(2:ℤ) ^ (64 - 1) ≤ x.val + y.val
    have hpow : (-(2:ℤ) ^ 63) ≤ 0 := by norm_num
    have : (0:ℤ) ≤ x.val + y.val := h0
    norm_num
    omega
  rw [dif_pos hb]
  refine ⟨_, rfl, ?_⟩
  show (Aeneas.Std.IScalar.ofIntCore (x.val + y.val) _).val = x.val + y.val
  have hmod : (x.val + y.val) % 2 ^ 64 = x.val + y.val := by
    have h1 : (0:ℤ) ≤ x.val + y.val := by omega
    have h2 : x.val + y.val < 2 ^ 64 := by
      have : (2:ℤ) ^ 63 ≤ 2 ^ 64 := by norm_num
      omega
    exact Int.emod_eq_of_lt h1 h2
  set x' : ℕ := ((x.val + y.val) % 2 ^ IScalarTy.I64.numBits).toNat with hx'
  have hx'eq : (x' : ℤ) = x.val + y.val := by
    rw [hx', show IScalarTy.I64.numBits = 64 from rfl]
    rw [Int.toNat_of_nonneg (by omega), hmod]
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  dsimp only
  rw [show (x.bv.toInt + y.bv.toInt) = x.val + y.val from rfl]
  have hx'lt : x' < 2 ^ 63 := by
    have : (x' : ℤ) < 2 ^ 63 := by rw [hx'eq]; exact hhi
    exact_mod_cast this
  have hproof : x' < 2 ^ (64:ℕ) := by
    calc x' < 2 ^ 63 := hx'lt
      _ ≤ 2 ^ 64 := by norm_num
  have hbound : 2 * BitVec.toNat (BitVec.ofNatLT x' hproof : BitVec 64) < 2 ^ 64 := by
    rw [BitVec.toNat_ofNatLT]
    have h2 : (2:ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  show BitVec.toInt (BitVec.ofNatLT x' hproof) = x.val + y.val
  rw [BitVec.toInt_eq_toNat_of_lt hbound, BitVec.toNat_ofNatLT]
  exact hx'eq

/-- Positions of set bits of `N` (only positions `0..N`). -/
def oneBitPositions (N : ℕ) : List ℕ :=
  (List.range (N + 1)).filter (fun k => N.testBit k)

/-- Number of set bits of `N`. -/
def popCount (N : ℕ) : ℕ := (oneBitPositions N).length

/-- Number of set bits of `n` in positions `[0, pos)`. -/
def setBitsBelow (n pos : ℕ) : ℕ :=
  ((List.range pos).filter (fun k => n.testBit k)).length

/-- A set bit of `n` at position `k` forces `k < pos` when `n < 2^pos`. -/
theorem testBit_lt_of_lt (n pos k : ℕ) (h : n < 2 ^ pos) (hk : n.testBit k = true) :
    k < pos := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hk
  have hkv : n / 2 ^ k % 2 = 1 := by simpa using hk
  have h2k : 2 ^ k ≤ n := by
    by_contra hlt
    push_neg at hlt
    have : n / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
    omega
  have : 2 ^ k < 2 ^ pos := lt_of_le_of_lt h2k h
  exact Nat.pow_lt_pow_iff_right (by norm_num) |>.mp this

/-- When `n < 2^pos`, every set bit of `n` lies below `pos`, so `popCount n`
equals the number of set bits below `pos`. -/
theorem popCount_eq_setBitsBelow (n pos : ℕ) (h : n < 2 ^ pos) :
    popCount n = setBitsBelow n pos := by
  unfold popCount oneBitPositions setBitsBelow
  set L1 := (List.range (n + 1)).filter (fun k => n.testBit k) with hL1
  set L2 := (List.range pos).filter (fun k => n.testBit k) with hL2
  have hnodup1 : L1.Nodup := (List.nodup_range).filter _
  have hnodup2 : L2.Nodup := (List.nodup_range).filter _
  have hsub1 : L1 ⊆ L2 := by
    intro k hk
    rw [hL1, List.mem_filter, List.mem_range] at hk
    rw [hL2, List.mem_filter, List.mem_range]
    exact ⟨testBit_lt_of_lt n pos k h hk.2, hk.2⟩
  have hsub2 : L2 ⊆ L1 := by
    intro k hk
    rw [hL2, List.mem_filter, List.mem_range] at hk
    rw [hL1, List.mem_filter, List.mem_range]
    refine ⟨?_, hk.2⟩
    -- k < n + 1: testBit n k true ⟹ k ≤ n
    by_contra hlt
    push_neg at hlt
    -- k ≥ n + 1 ⟹ testBit n k = false
    have hnk : n < 2 ^ k := by
      have h1 : 2 ^ n > n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ k := by
        apply Nat.pow_le_pow_right (by norm_num); omega
      omega
    have hd0 : n / 2 ^ k = 0 := Nat.div_eq_of_lt hnk
    have htb : n.testBit k = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hd0]; simp
    exact absurd hk.2 (by simp [htb])
  have hfeq : L1.toFinset = L2.toFinset := by
    apply Finset.Subset.antisymm
    · intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub1 hx
    · intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact hsub2 hx
  have hc1 : L1.toFinset.card = L1.length := by
    rw [List.card_toFinset, hnodup1.dedup]
  have hc2 : L2.toFinset.card = L2.length := by
    rw [List.card_toFinset, hnodup2.dedup]
  rw [← hc1, ← hc2, hfeq]

/-- Adding one more position adds exactly the bit at that position. -/
theorem setBitsBelow_succ (n pos : ℕ) :
    setBitsBelow n (pos + 1) = setBitsBelow n pos + (if n.testBit pos then 1 else 0) := by
  unfold setBitsBelow
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  -- filter over [pos] has length 1 if testBit true else 0
  rcases Bool.eq_false_or_eq_true (n.testBit pos) with hb | hb
  · rw [if_pos hb]
    rw [show (([pos]).filter (fun k => n.testBit k)) = [pos] by
      rw [List.filter_singleton]; simp [hb]]
    simp
  · rw [if_neg (by simp [hb])]
    rw [show (([pos]).filter (fun k => n.testBit k)) = [] by
      rw [List.filter_singleton]; simp [hb]]
    simp

/-- The bit value at position `pos` of `n` equals `m % 2` when `m = n >>> pos`. -/
theorem bit_relation (n pos : ℕ) (m : Std.I64) (hm : m.val.toNat = n / 2 ^ pos)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m.val) :
    ∃ i0 m1 : Std.I64, m % 2#i64 = Result.ok i0 ∧
      m / 2#i64 = Result.ok m1 ∧
      (i0.val = if n.testBit pos = true then 1 else 0) ∧
      m1.val = m.val.tdiv 2 := by
  have hb2 : (2#i64 : Std.I64).val ≠ 0 := by show (2 : ℤ) ≠ 0; norm_num
  obtain ⟨i0, hi0, hi0v⟩ := val_mod m 2#i64 hb2
  obtain ⟨m1, hm1, hm1v⟩ := val_div_two m hm0
  refine ⟨i0, m1, hi0, hm1, ?_, hm1v⟩
  -- i0.val = m.val.tmod 2 = (n/2^pos) % 2 = testBit n pos
  rw [hi0v]
  have h2val : ((2#i64 : Std.I64)).val = 2 := by show (2 : ℤ) = 2; rfl
  rw [h2val]
  have htm : m.val.tmod 2 = (m.val.toNat % 2 : ℕ) := by
    rw [Int.tmod_eq_emod_of_nonneg hm0]
    conv_lhs => rw [show m.val = ((m.val.toNat : ℤ)) from (Int.toNat_of_nonneg hm0).symm]
    push_cast
    ring
  rw [htm]
  have htb : n.testBit pos = decide (n / 2 ^ pos % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  rw [hm, htb]
  split
  · rename_i hc
    have hc2 : n / 2 ^ pos % 2 = 1 := by simpa using hc
    rw [hc2]; norm_num
  · rename_i hc
    have hc' : ¬ n / 2 ^ pos % 2 = 1 := by simpa using hc
    have : n / 2 ^ pos % 2 = 0 := by omega
    rw [this]; norm_num

/-- Invariant on the loop state with respect to the fixed constant `n`. -/
def GoodState (n : ℕ) (m pos last best : Std.I64) : Prop :=
  0 ≤ m.val ∧ 0 ≤ best.val ∧ 0 ≤ pos.val ∧
  (last.val = -1 ∨ (0 ≤ last.val ∧ last.val < pos.val)) ∧
  m.val.toNat = n / 2 ^ pos.val.toNat ∧
  (setBitsBelow n pos.val.toNat ≥ 1 → 0 ≤ last.val) ∧
  (setBitsBelow n pos.val.toNat ≥ 2 → 1 ≤ best.val)

/-- Characterization of the loop by strong induction on `m.val.toNat`. -/
theorem loop_char (n : ℕ) (hpc : 2 ≤ popCount n) (hnbig : n < 2 ^ 62) :
    ∀ k : ℕ, ∀ m pos last best : Std.I64,
      m.val.toNat = k → GoodState n m pos last best →
      ∃ bf : Std.I64, Aegis.BinaryGap.binary_gap_loop m pos last best = Result.ok bf ∧
        1 ≤ bf.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro m pos last best hk hP
    obtain ⟨hm0, hbest0, hpos0, hlast, hmrel, hlast1, hbest2⟩ := hP
    by_cases hmpos : 0 < m.val
    · -- step case
      -- m > 0
      have hmgt : (0#i64 : Std.I64) < m := (IScalar.lt_equiv _ _).mpr hmpos
      have h0val : (0#i64 : Std.I64).val = 0 := rfl
      have hmval0 : 0 ≤ m.val := hmpos.le
      -- bit relation
      obtain ⟨i0, m1, hi, hm1, hi0v, hm1v⟩ :=
        bit_relation n pos.val.toNat m hmrel (Nat.zero_le n) hmval0
      -- pos + 1
      have hpos0' : (0:ℤ) ≤ pos.val := hpos0
      -- m > 0 ⟹ n ≥ 2^pos ⟹ pos < 62
      have hmtoNat1 : 1 ≤ m.val.toNat := by omega
      have hn_ge : 2 ^ pos.val.toNat ≤ n := by
        by_contra hlt
        push_neg at hlt
        have hd0 : n / 2 ^ pos.val.toNat = 0 := Nat.div_eq_of_lt hlt
        omega
      have hposlt62 : pos.val.toNat < 62 := by
        by_contra hge
        push_neg at hge
        have : (2:ℕ) ^ 62 ≤ 2 ^ pos.val.toNat := Nat.pow_le_pow_right (by norm_num) hge
        omega
      have hposlt : pos.val < 9223372036854775808 := by
        have := BitVec.toInt_lt (w := 64) (x := pos.bv)
        simpa using this
      obtain ⟨p1, hp1, hp1v⟩ :
          ∃ p1 : Std.I64, pos + 1#i64 = Result.ok p1 ∧ p1.val = pos.val + 1 := by
        have hub : pos.val + (1#i64 : Std.I64).val < 2 ^ 63 := by
          have hposN : pos.val = (pos.val.toNat : ℤ) := (Int.toNat_of_nonneg hpos0').symm
          show pos.val + 1 < 9223372036854775808
          omega
        have hlb : (0:ℤ) ≤ pos.val + (1#i64 : Std.I64).val := by
          show (0:ℤ) ≤ pos.val + 1; omega
        obtain ⟨p1, hp1, hp1v⟩ := val_add pos 1#i64 hlb hub
        exact ⟨p1, hp1, hp1v⟩
      -- m1 < k
      have hm1lt : m1.val.toNat < k := by
        rw [← hk]
        show m1.val.toNat < m.val.toNat
        rw [show m1.val = m.val.tdiv 2 from hm1v]
        -- m.val.tdiv 2 < m.val since m.val ≥ 1
        have heq := Int.tdiv_mul_add_tmod m.val 2
        have hr0 : 0 ≤ m.val.tmod 2 := Int.tmod_nonneg 2 hmval0
        have hr2 : m.val.tmod 2 < 2 := Int.tmod_lt_of_pos m.val (by norm_num)
        have hdiv_nonneg : 0 ≤ m.val.tdiv 2 := by
          rcases lt_or_ge 0 (m.val.tdiv 2) with h | h
          · exact le_of_lt h
          · nlinarith [heq, hr0, hmpos]
        have hlt : m.val.tdiv 2 < m.val := by nlinarith [heq, hr0, hr2, hmpos]
        exact (Int.toNat_lt_toNat hmpos).mpr hlt
      have h1val : (1#i64 : Std.I64).val = 1 := rfl
      have hm1v' : m1.val = m.val.tdiv 2 := hm1v
      have hdiv_nonneg' : (0:ℤ) ≤ m.val.tdiv 2 := by
        rcases lt_or_ge 0 (m.val.tdiv 2) with h | h
        · exact le_of_lt h
        · nlinarith [Int.tdiv_mul_add_tmod m.val 2, Int.tmod_nonneg 2 hmval0, Int.tmod_lt_of_pos (b := 2) m.val (by norm_num), hmpos]
      -- split on the bit at position pos.val.toNat
      rcases Bool.eq_false_or_eq_true (n.testBit pos.val.toNat) with hbit | hbit
      · -- bit = true: first set bit seen
        have hi0eq : i0 = 1#i64 := by
          apply IScalar.val_eq_imp i0 (1#i64)
          rw [hi0v, hbit]; norm_num
        have hp1N : p1.val.toNat = pos.val.toNat + 1 := by rw [hp1v]; omega
        have hsbitsInc : setBitsBelow n p1.val.toNat =
            setBitsBelow n pos.val.toNat + 1 := by
          rw [hp1N, setBitsBelow_succ, if_pos hbit]
        rcases hlast with hlastneg | hlastpos
        · -- last = -1: else branch, lp1 = pos, bp1 = best
          -- setBitsBelow n pos = 0
          have hzero : setBitsBelow n pos.val.toNat = 0 := by
            by_contra hne
            have hge1 : setBitsBelow n pos.val.toNat ≥ 1 := by omega
            have := hlast1 hge1
            rw [hlastneg] at this; norm_num at this
          have hbody : Aegis.BinaryGap.binary_gap_loop.body m pos last best =
              Result.ok (ControlFlow.cont (m1, p1, pos, best)) := by
            apply body_step m pos last best hmgt i0 m1 p1 pos best hi hm1 hp1
            rw [if_pos hi0eq, if_neg]
            intro hge
            have : (0#i64 : Std.I64).val ≤ last.val := (IScalar.le_equiv _ _).mp hge
            rw [h0val, hlastneg] at this; norm_num at this
          have hloop : Aegis.BinaryGap.binary_gap_loop m pos last best =
              Aegis.BinaryGap.binary_gap_loop m1 p1 pos best := by
            rw [loop_unfold, hbody]; exact bind_ok _ _
          have hgood : GoodState n m1 p1 pos best := by
            refine ⟨?_, hbest0, by omega, Or.inr ⟨hpos0, by omega⟩, ?_, ?_, ?_⟩
            · show (0:ℤ) ≤ m1.val; rw [hm1v']; exact hdiv_nonneg'
            · show m1.val.toNat = n / 2 ^ p1.val.toNat
              rw [hm1v', hp1N]
              have hdiv_eq : m.val.tdiv 2 = ((m.val.toNat : ℤ) / 2) := by
                rw [Int.tdiv_eq_ediv_of_nonneg hmval0]
                conv_lhs => rw [show m.val = ((m.val.toNat : ℤ)) from
                  (Int.toNat_of_nonneg hmval0).symm]
              rw [hdiv_eq]
              show (m.val.toNat / 2 : ℕ) = n / 2 ^ (pos.val.toNat + 1)
              rw [hmrel, Nat.div_div_eq_div_mul]; congr 1
            · -- setBitsBelow n p1 ≥ 1 → 0 ≤ pos
              intro _; exact hpos0
            · -- setBitsBelow n p1 ≥ 2 → 1 ≤ best: but setBitsBelow n p1 = 1
              intro hge
              rw [hsbitsInc, hzero] at hge
              omega
          obtain ⟨bf, hbf_eq, hbf_ge⟩ :=
            IH m1.val.toNat hm1lt m1 p1 pos best rfl hgood
          exact ⟨bf, by rw [hloop, hbf_eq], hbf_ge⟩
        · -- last ≥ 0: if branch, lp1 = pos, bp1 = max(distance, best)
          obtain ⟨hl0, hlpos⟩ := hlastpos
          -- distance = pos - last
          have hdge0 : (0:ℤ) ≤ pos.val - last.val := by omega
          have hdhi : pos.val - last.val < 2^63 := by
            have hpl : pos.val < 9223372036854775808 := by
              have := BitVec.toInt_lt (w := 64) (x := pos.bv)
              simpa using this
            have hln : last.val < 9223372036854775808 := by
              have := BitVec.toInt_lt (w := 64) (x := last.bv)
              simpa using this
            show pos.val - last.val < 9223372036854775808
            omega
          obtain ⟨d, hd_eq, hdv⟩ := val_sub pos last hdge0 hdhi
          have hd1 : (1:ℤ) ≤ d.val := by
            rw [hdv]; omega
          -- compare with best: new best
          have hbestval : (0:ℤ) ≤ best.val := hbest0
          -- the inner if: if distance > best then ok distance else ok best
          -- we need the value lp1=pos, bp1 = the chosen one
          have hlast_ge : (0#i64 : Std.I64) ≤ last :=
            (IScalar.le_equiv _ _).mpr (by rw [h0val]; exact hl0)
          rcases lt_or_ge best d with hcmp | hcmp
          · -- distance > best: new best = distance
            have hbody : Aegis.BinaryGap.binary_gap_loop.body m pos last best =
                Result.ok (ControlFlow.cont (m1, p1, pos, d)) := by
              apply body_step m pos last best hmgt i0 m1 p1 pos d hi hm1 hp1
              rw [if_pos hi0eq, if_pos hlast_ge, hd_eq]
              simp only [bind_ok]
              rw [if_pos hcmp]
              exact bind_ok _ _
            have hloop : Aegis.BinaryGap.binary_gap_loop m pos last best =
                Aegis.BinaryGap.binary_gap_loop m1 p1 pos d := by
              rw [loop_unfold, hbody]; exact bind_ok _ _
            have hgood : GoodState n m1 p1 pos d := by
              refine ⟨?_, ?_, by omega, Or.inr ⟨hpos0, by omega⟩, ?_, ?_, ?_⟩
              · show (0:ℤ) ≤ m1.val; rw [hm1v']; exact hdiv_nonneg'
              · show (0:ℤ) ≤ d.val; rw [hdv]; omega
              · show m1.val.toNat = n / 2 ^ p1.val.toNat
                rw [hm1v', hp1N]
                have hdiv_eq : m.val.tdiv 2 = ((m.val.toNat : ℤ) / 2) := by
                  rw [Int.tdiv_eq_ediv_of_nonneg hmval0]
                  conv_lhs => rw [show m.val = ((m.val.toNat : ℤ)) from
                    (Int.toNat_of_nonneg hmval0).symm]
                rw [hdiv_eq]
                show (m.val.toNat / 2 : ℕ) = n / 2 ^ (pos.val.toNat + 1)
                rw [hmrel, Nat.div_div_eq_div_mul]; congr 1
              · intro _; exact hpos0
              · -- setBitsBelow n p1 ≥ 2 → 1 ≤ d
                intro _; exact hd1
            obtain ⟨bf, hbf_eq, hbf_ge⟩ :=
              IH m1.val.toNat hm1lt m1 p1 pos d rfl hgood
            exact ⟨bf, by rw [hloop, hbf_eq], hbf_ge⟩
          · -- best ≥ distance: new best = best
            have hbody : Aegis.BinaryGap.binary_gap_loop.body m pos last best =
                Result.ok (ControlFlow.cont (m1, p1, pos, best)) := by
              apply body_step m pos last best hmgt i0 m1 p1 pos best hi hm1 hp1
              rw [if_pos hi0eq, if_pos hlast_ge, hd_eq]
              simp only [bind_ok]
              rw [if_neg (by exact not_lt.mpr hcmp)]
              exact bind_ok _ _
            have hloop : Aegis.BinaryGap.binary_gap_loop m pos last best =
                Aegis.BinaryGap.binary_gap_loop m1 p1 pos best := by
              rw [loop_unfold, hbody]; exact bind_ok _ _
            have hgood : GoodState n m1 p1 pos best := by
              refine ⟨?_, hbest0, by omega, Or.inr ⟨hpos0, by omega⟩, ?_, ?_, ?_⟩
              · show (0:ℤ) ≤ m1.val; rw [hm1v']; exact hdiv_nonneg'
              · show m1.val.toNat = n / 2 ^ p1.val.toNat
                rw [hm1v', hp1N]
                have hdiv_eq : m.val.tdiv 2 = ((m.val.toNat : ℤ) / 2) := by
                  rw [Int.tdiv_eq_ediv_of_nonneg hmval0]
                  conv_lhs => rw [show m.val = ((m.val.toNat : ℤ)) from
                    (Int.toNat_of_nonneg hmval0).symm]
                rw [hdiv_eq]
                show (m.val.toNat / 2 : ℕ) = n / 2 ^ (pos.val.toNat + 1)
                rw [hmrel, Nat.div_div_eq_div_mul]; congr 1
              · intro _; exact hpos0
              · -- setBitsBelow n p1 ≥ 2 → 1 ≤ best: best ≥ d ≥ 1
                intro _
                have hdle : d.val ≤ best.val := (IScalar.le_equiv _ _).mp hcmp
                omega
            obtain ⟨bf, hbf_eq, hbf_ge⟩ :=
              IH m1.val.toNat hm1lt m1 p1 pos best rfl hgood
            exact ⟨bf, by rw [hloop, hbf_eq], hbf_ge⟩
      · -- bit = false: lp1 = last, bp1 = best
        have hi0ne : i0 ≠ 1#i64 := by
          intro heq
          have hv : i0.val = (1#i64 : Std.I64).val := by rw [heq]
          rw [h1val, hi0v, hbit] at hv
          norm_num at hv
        have hbody : Aegis.BinaryGap.binary_gap_loop.body m pos last best =
            Result.ok (ControlFlow.cont (m1, p1, last, best)) := by
          apply body_step m pos last best hmgt i0 m1 p1 last best hi hm1 hp1
          rw [if_neg hi0ne]
        have hloop : Aegis.BinaryGap.binary_gap_loop m pos last best =
            Aegis.BinaryGap.binary_gap_loop m1 p1 last best := by
          rw [loop_unfold, hbody]; exact bind_ok _ _
        have hp1N : p1.val.toNat = pos.val.toNat + 1 := by rw [hp1v]; omega
        -- setBitsBelow unchanged at the new position since the bit is false
        have hsbits : setBitsBelow n p1.val.toNat = setBitsBelow n pos.val.toNat := by
          rw [hp1N, setBitsBelow_succ, if_neg (by simp [hbit])]; omega
        have hgood : GoodState n m1 p1 last best := by
          refine ⟨?_, hbest0, by omega, ?_, ?_, ?_, ?_⟩
          · show (0:ℤ) ≤ m1.val; rw [hm1v']; exact hdiv_nonneg'
          · -- last disjunct: last < p1.val (= pos.val + 1)
            rcases hlast with hl | hl
            · exact Or.inl hl
            · refine Or.inr ⟨hl.1, ?_⟩
              show last.val < p1.val
              rw [hp1v]; omega
          · -- m1.val.toNat = n / 2^(p1.val.toNat)
            show m1.val.toNat = n / 2 ^ p1.val.toNat
            rw [hm1v', hp1N]
            have hdiv_eq : m.val.tdiv 2 = ((m.val.toNat : ℤ) / 2) := by
              rw [Int.tdiv_eq_ediv_of_nonneg hmval0]
              conv_lhs => rw [show m.val = ((m.val.toNat : ℤ)) from (Int.toNat_of_nonneg hmval0).symm]
            rw [hdiv_eq]
            show (m.val.toNat / 2 : ℕ) = n / 2 ^ (pos.val.toNat + 1)
            rw [hmrel, Nat.div_div_eq_div_mul]
            congr 1
          · rw [hsbits]; exact hlast1
          · rw [hsbits]; exact hbest2
        obtain ⟨bf, hbf_eq, hbf_ge⟩ := IH m1.val.toNat hm1lt m1 p1 last best rfl hgood
        exact ⟨bf, by rw [hloop, hbf_eq], hbf_ge⟩
    · -- termination case: m ≤ 0
      have hmle : m.val ≤ 0 := by omega
      -- binary_gap_loop terminates returning best
      have hbody : Aegis.BinaryGap.binary_gap_loop m pos last best =
          Result.ok best := by
        rw [loop_unfold]
        have hcond : ¬ (m > 0#i64) := by
          intro hlt
          have hlt' : (0#i64 : Std.I64).val < m.val := (IScalar.lt_equiv _ _).mp hlt
          have h0 : (0#i64 : Std.I64).val = 0 := rfl
          omega
        unfold Aegis.BinaryGap.binary_gap_loop.body
        rw [if_neg hcond]
        exact bind_ok _ _
      -- m = 0 ⟹ n < 2^pos ⟹ popCount n = setBitsBelow n pos ≥ 2
      have hnlt : n < 2 ^ pos.val.toNat := by
        have hz : n / 2 ^ pos.val.toNat = 0 := by omega
        by_contra hge
        push_neg at hge
        have : 1 ≤ n / 2 ^ pos.val.toNat := Nat.one_le_div_iff (by positivity) |>.mpr hge
        omega
      have hpcpos : 2 ≤ setBitsBelow n pos.val.toNat := by
        have := popCount_eq_setBitsBelow n pos.val.toNat hnlt
        omega
      exact ⟨best, hbody, hbest2 hpcpos⟩

theorem probe_val_lt (a b : Std.I64) (h : a < b) : a.val < b.val :=
  (IScalar.lt_equiv a b).mp h

theorem probe_val_inj (a b : Std.I64) (h : a.val = b.val) : a = b :=
  IScalar.val_eq_imp a b h

theorem spec_4 (n r : Std.I64)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 1000000000)
    (hpop : 2 ≤ popCount n.val.toNat)
    (hr : Aegis.BinaryGap.binary_gap n = ok r) :
    0 < r.val := by
  -- big-number bound: n.val.toNat < 2^62
  have hnbig : n.val.toNat < 2 ^ 62 := by
    have h1 : n.val.toNat ≤ 1000000000 := by
      have : (n.val.toNat : ℤ) = n.val := Int.toNat_of_nonneg (by omega)
      omega
    have h2 : (1000000000 : ℕ) < 2 ^ 62 := by norm_num
    omega
  -- initial good state
  have hinit : GoodState n.val.toNat n 0#i64 (-1)#i64 0#i64 := by
    refine ⟨?_, ?_, ?_, Or.inl ?_, ?_, ?_, ?_⟩
    · show (0:ℤ) ≤ n.val; omega
    · show (0:ℤ) ≤ (0#i64 : Std.I64).val; rfl
    · show (0:ℤ) ≤ (0#i64 : Std.I64).val; rfl
    · show ((-1)#i64 : Std.I64).val = -1; rfl
    · show n.val.toNat = n.val.toNat / 2 ^ (0#i64 : Std.I64).val.toNat
      norm_num
    · -- setBitsBelow n 0 ≥ 1 is false
      intro hge
      have : setBitsBelow n.val.toNat (0#i64 : Std.I64).val.toNat = 0 := by rfl
      omega
    · intro hge
      have : setBitsBelow n.val.toNat (0#i64 : Std.I64).val.toNat = 0 := by rfl
      omega
  -- apply the characterization
  obtain ⟨bf, hbf_eq, hbf_ge⟩ :=
    loop_char n.val.toNat hpop hnbig n.val.toNat n 0#i64 (-1)#i64 0#i64 rfl hinit
  -- binary_gap n = binary_gap_loop n 0 (-1) 0 = ok bf, so r = bf
  have hreq : r = bf := by
    have hrbf : (Result.ok r : Result Std.I64) = Result.ok bf := by
      rw [← hr]
      show Aegis.BinaryGap.binary_gap n = Result.ok bf
      rw [show Aegis.BinaryGap.binary_gap n =
        Aegis.BinaryGap.binary_gap_loop n 0#i64 (-1)#i64 0#i64 from rfl, hbf_eq]
    exact result_ok_inj hrbf
  rw [hreq]
  omega

end AegisSpec.BinaryGap
