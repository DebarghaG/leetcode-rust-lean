import Aegis.MaximumSumOfHeights.Code.Funs

/-
Proof of `spec_4` (beautiful-towers-i).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaximumSumOfHeights.Eval

open Aeneas Aeneas.Std Result ControlFlow
open Aegis.MaximumSumOfHeights

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- Value of `ofIntCore` for a nonnegative integer below `2^63`. -/
theorem ofIntCore_val (x : ℤ) (hx0 : 0 ≤ x) (h : x < 2^63) :
    (IScalar.ofIntCore (ty := IScalarTy.I64) x
      (by simp only [IScalarTy.numBits]; norm_num; exact ⟨by omega, by omega⟩)).val = x := by
  show (IScalar.ofIntCore (ty := IScalarTy.I64) x _).bv.toInt = x
  unfold IScalar.ofIntCore BitVec.toInt
  simp only [IScalarTy.numBits]
  have key : (({ toFin := ⟨(x % 2 ^ 64).toNat, by omega⟩ } : BitVec 64).toNat : ℤ)
      = ((x % 2 ^ 64).toNat : ℤ) := rfl
  have hxmod : ((x % 2 ^ 64).toNat : ℤ) = x := by
    have : x % 2 ^ 64 = x := by omega
    omega
  rw [key, hxmod]
  have : (2 : ℤ) * x < 2 ^ 64 := by nlinarith
  split_ifs with hc <;> omega

/-- The `Std.I64` addition `a + b` succeeds (no overflow) when `a,b ≥ 0` and the sum
is below `2^63`, and yields the expected value. -/
theorem i64_add_ok (a b : Std.I64) (ha : 0 ≤ a.val) (hb : 0 ≤ b.val)
    (hub : a.val + b.val < 2^63) :
    ∃ c : Std.I64, a + b = ok c ∧ c.val = a.val + b.val := by
  have hproof : (-2 ^ (IScalarTy.I64.numBits - 1) ≤ a.val + b.val ∧
      a.val + b.val < 2 ^ (IScalarTy.I64.numBits - 1)) := by
    simp only [IScalarTy.numBits] at *
    constructor <;> omega
  refine ⟨IScalar.ofIntCore (ty := IScalarTy.I64) (a.val + b.val) hproof, ?_, ?_⟩
  · show IScalar.add a b = _
    unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
    have hcb : IScalar.check_bounds IScalarTy.I64 (↑a + ↑b) = true := by
      simp only [IScalar.check_bounds, IScalarTy.numBits]
      norm_num
      refine ⟨by omega, by omega⟩
    rw [dif_pos hcb]
    rfl
  · exact ofIntCore_val _ (by omega) hub

/-- Indexing a slice through `index_usize` succeeds when the index is in bounds. -/
theorem index_usize_eq {α : Type} (v : Slice α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i]'hi) := by
  show (match v.val[(i.val)]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = _
  have hget : (v.val)[(i.val)]? = some ((v.val)[(i.val)]'hi) :=
    List.getElem?_eq_getElem hi
  rw [hget]
  rfl

/-- Subtracting `1` from a `Usize` whose value is at least `1`. -/
theorem usb_one (i : Std.Usize) (hi : 1 ≤ i.val) :
    ∃ u : Std.Usize, (i - 1#usize : Result (Std.Usize)) = ok u ∧ u.val = i.val - 1 := by
  have hmax := UScalar.hmax i
  have heq : (i - 1#usize : Result (Std.Usize)) =
      UScalar.sub i (1#usize) := rfl
  rw [heq]
  unfold UScalar.sub
  have hc : ¬ (i.val < (1#usize).val) := by
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]; omega
  rw [if_neg hc]
  refine ⟨(BitVec.ofNat UScalarTy.Usize.numBits (i.val - (1#usize).val))#uscalar, rfl, ?_⟩
  show ((i.val - (1#usize).val) % 2 ^ UScalarTy.Usize.numBits) = i.val - 1
  have h1 : (1#usize).val = 1 := rfl
  rw [h1]
  have hlt : i.val - 1 < 2 ^ UScalarTy.Usize.numBits := by omega
  exact Nat.mod_eq_of_lt hlt

/-- Adding `1` to a `Usize` whose value is below `2^numBits`. -/
theorem usn_one_add (j : Std.Usize) (hj : j.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (j + 1#usize : Result (Std.Usize)) = ok (UScalar.ofNatCore (j.val + 1) hj) := by
  have heq : (j + 1#usize : Result (Std.Usize)) = UScalar.add j (1#usize) := rfl
  rw [heq]
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  have hcb : UScalar.check_bounds UScalarTy.Usize (j.val + (1#usize).val) = true := by
    have h1 : (1#usize).val = 1 := rfl
    simp only [UScalar.check_bounds, h1]
    rw [Bool.decide_iff]; exact hj
  rw [dif_pos hcb]
  rfl

/-- Reduce a `loop` one step when its body computes a `cont`. -/
theorem loop_step_cont {σ τ : Type} (body : σ → Result (ControlFlow σ τ))
    (init s : σ) (h : body init = ok (cont s)) :
    (do loop (fun x => body x) init) = (do loop (fun x => body x) s) := by
  conv_lhs => unfold loop
  conv_lhs => rw [h]
  exact bind_ok _ _

/-- Reduce a `loop` to completion when its body computes a `done`. -/
theorem loop_step_done {σ τ : Type} (body : σ → Result (ControlFlow σ τ))
    (init : σ) (x : τ) (h : body init = ok (done x)) :
    (do loop (fun x => body x) init) = ok x := by
  conv_lhs => unfold loop
  conv_lhs => rw [h]
  exact bind_ok _ _

/-- The left loop (`loop0_loop0`) only increases its total, and the total stays
bounded by `total + k * B` where `k` is the number of remaining iterations. -/
theorem left_loop_bound (heights : Slice Std.I64) (B : ℤ) (hB : 0 ≤ B)
    (h_bndB : ∀ (idx : Nat) (h : idx < heights.val.length),
      1 ≤ (heights.val[idx]'h).val ∧ (heights.val[idx]'h).val ≤ B) :
    ∀ (k : Nat) (total prev : Std.I64) (i : Std.Usize),
      i.val = k → i.val ≤ heights.val.length →
      0 ≤ total.val → 0 ≤ prev.val → prev.val ≤ B → total.val + k * B < 2^63 →
      ∃ L : Std.I64,
        maximum_sum_of_heights_loop0_loop0 heights total prev i = ok L ∧
        total.val ≤ L.val ∧ L.val ≤ total.val + k * B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro total prev i hik htot htot2 hprev hprevB htop
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · -- i.val = 0: body immediately returns done total
      have hcond : ¬ (i > 0#usize) := by
        intro h
        have : (0#usize).val < i.val := h
        omega
      have hbody : maximum_sum_of_heights_loop0_loop0.body heights total prev i
          = ok (done total) := by
        unfold maximum_sum_of_heights_loop0_loop0.body
        rw [if_neg hcond]
      have hloop : maximum_sum_of_heights_loop0_loop0 heights total prev i = ok total :=
        loop_step_done _ (total, prev, i) total hbody
      refine ⟨total, hloop, le_refl _, ?_⟩
      have hk0 : (k : ℤ) = 0 := by
        have : k = 0 := by omega
        exact_mod_cast this
      rw [hk0]
      simp
    · -- i.val > 0: one iteration, then recurse on i-1
      have hcond : (i > 0#usize) := hipos
      have hi1len : i.val - 1 < heights.val.length := by omega
      -- name the sub-results
      obtain ⟨u1, hu1, hu1val⟩ := usb_one i hipos
      -- value at index i-1
      have hvlen : (u1.val) < heights.val.length := by rw [hu1val]; exact hi1len
      have hvres := index_usize_eq heights u1 hvlen
      -- the value v at index i-1
      set v : Std.I64 := heights.val[u1]'hvlen with hvdef
      -- bound on v.val: 1 ≤ v.val ≤ B
      have hvbnd := h_bndB u1.val hvlen
      have hvval0 : (0:ℤ) ≤ v.val := le_trans (by norm_num) hvbnd.1
      have hvvalB : v.val ≤ B := hvbnd.2
      -- The body computes cont(total1, w, u1) where w is the added value
      -- (min of v and prev) and total1 = total + w.
      -- In both branches, w.val ∈ [0,B], so total1.val = total.val + w.val.
      -- We package the per-branch facts and then apply the IH.
      have key : ∀ (w : Std.I64) (total1 : Std.I64), 0 ≤ w.val → w.val ≤ B →
          total + w = ok total1 →
          (maximum_sum_of_heights_loop0_loop0.body heights total prev i
            = ok (cont (total1, w, u1)) →
          ∃ L, maximum_sum_of_heights_loop0_loop0 heights total prev i = ok L ∧
            total.val ≤ L.val ∧ L.val ≤ total.val + k * B) := by
        intro w total1 hw0 hwB hadd hbody
        -- recurse via the loop step
        have hstep : maximum_sum_of_heights_loop0_loop0 heights total prev i
            = maximum_sum_of_heights_loop0_loop0 heights total1 w u1 := by
          have hbc : (fun p => maximum_sum_of_heights_loop0_loop0.body heights
              p.1 p.2.1 p.2.2) (total, prev, i)
              = ok (cont (total1, w, u1)) := by
            show maximum_sum_of_heights_loop0_loop0.body heights total prev i = _
            rw [hbody]
          exact loop_step_cont _ _ _ hbc
        rw [hstep]
        -- value of total1
        have htotal1val : total1.val = total.val + w.val := by
          obtain ⟨c, hc, hcval⟩ := i64_add_ok total w htot2 hw0
            (by nlinarith [htop])
          have hthis : (total + w) = ok c := hc
          rw [hadd] at hthis
          have heq : total1 = c := by
            simp only [Result.ok.injEq] at hthis; exact hthis
          rw [heq, hcval]
        -- apply IH with m = u1.val = i.val - 1 < k
        have hmlt : u1.val < k := by omega
        have hi1len' : u1.val ≤ heights.val.length := by rw [hu1val]; omega
        have htot1_0 : (0:ℤ) ≤ total1.val := by rw [htotal1val]; omega
        have hw0' : (0:ℤ) ≤ w.val := hw0
        have hbound : total1.val + (u1.val : ℤ) * B < 2^63 := by
          rw [htotal1val]; nlinarith [htop, hwB]
        obtain ⟨L, hL, hL1, hL2⟩ := IH u1.val hmlt total1 w u1
          rfl hi1len' htot1_0 hw0' hwB hbound
        have htot_le : total.val ≤ total1.val := by rw [htotal1val]; omega
        refine ⟨L, hL, le_trans htot_le hL1, ?_⟩
        -- L.val ≤ total1.val + u1.val * B ≤ total.val + k * B
        have hik' : (i.val : ℤ) = (u1.val : ℤ) + 1 := by
          have : i.val = u1.val + 1 := by omega
          exact_mod_cast this
        have hle : total1.val + (u1.val : ℤ) * B ≤ total.val + (k : ℤ) * B := by
          rw [htotal1val]
          have hwle : w.val ≤ B := hwB
          have hk_eq : (k : ℤ) = (i.val : ℤ) := by exact_mod_cast hik.symm
          rw [hk_eq, hik']
          push_cast
          nlinarith
        omega
      -- Now split on the condition `v > prev` to produce the concrete `w`.
      rcases lt_or_ge prev v with hlt | hge
      · -- v > prev: branch returns ok prev, so w = prev
        have hk1 : (1:ℤ) ≤ (k:ℤ) := by
          have h : (1:ℤ) ≤ (i.val:ℤ) := by exact_mod_cast hipos
          have hikz : (i.val:ℤ) = (k:ℤ) := by exact_mod_cast hik
          omega
        obtain ⟨total1, hadd, haddval⟩ := i64_add_ok total prev htot2 hprev
          (by nlinarith [htop, hprevB, hk1, hB])
        have hbody : maximum_sum_of_heights_loop0_loop0.body heights total prev i
            = ok (cont (total1, prev, u1)) := by
          unfold maximum_sum_of_heights_loop0_loop0.body
          simp only [if_pos hcond, hu1, hvres, if_pos hlt, bind_ok, hadd]
        exact key prev total1 hprev hprevB hadd hbody
      · -- v ≤ prev: branch returns ok v, so w = v
        have hk1 : (1:ℤ) ≤ (k:ℤ) := by
          have h : (1:ℤ) ≤ (i.val:ℤ) := by exact_mod_cast hipos
          have hikz : (i.val:ℤ) = (k:ℤ) := by exact_mod_cast hik
          omega
        obtain ⟨total1, hadd, haddval⟩ := i64_add_ok total v htot2 hvval0
          (by nlinarith [htop, hvvalB, hk1, hB])
        have hbody : maximum_sum_of_heights_loop0_loop0.body heights total prev i
            = ok (cont (total1, v, u1)) := by
          unfold maximum_sum_of_heights_loop0_loop0.body
          have hvprev : ¬ (v > prev) := not_lt.mpr hge
          simp only [if_pos hcond, hu1, hvres, if_neg hvprev, bind_ok, hadd]
        exact key v total1 hvval0 hvvalB hadd hbody

/-- The right loop (`loop0_loop1`) only increases its total. -/
theorem right_loop_bound (heights : Slice Std.I64) (B : ℤ) (hB : 0 ≤ B)
    (h_bndB : ∀ (idx : Nat) (h : idx < heights.val.length),
      1 ≤ (heights.val[idx]'h).val ∧ (heights.val[idx]'h).val ≤ B) :
    ∀ (n : Std.Usize) (m : Nat) (total prev : Std.I64) (j : Std.Usize),
      j.val + m = n.val → n.val ≤ heights.val.length →
      heights.val.length < 2 ^ UScalarTy.Usize.numBits →
      0 ≤ total.val → 0 ≤ prev.val → prev.val ≤ B → total.val + m * B < 2^63 →
      ∃ R : Std.I64,
        maximum_sum_of_heights_loop0_loop1 heights n total prev j = ok R ∧
        total.val ≤ R.val ∧ R.val ≤ total.val + m * B := by
  intro n m
  induction m with
  | zero =>
    intro total prev j hjm hnlen husize htot2 hprev hprevB htop
    -- j.val = n, so body returns done total
    have hjn : ¬ (j < n) := by
      intro h
      have : j.val < n.val := h
      omega
    have hbody : maximum_sum_of_heights_loop0_loop1.body heights n total prev j
        = ok (done total) := by
      unfold maximum_sum_of_heights_loop0_loop1.body
      rw [if_neg hjn]
    have hloop : maximum_sum_of_heights_loop0_loop1 heights n total prev j = ok total :=
      loop_step_done _ (total, prev, j) total hbody
    refine ⟨total, hloop, le_refl _, ?_⟩
    simp
  | succ m IH =>
    intro total prev j hjm hnlen husize htot2 hprev hprevB htop
    have hjn : j.val < n.val := by omega
    have hcond : (j < n) := hjn
    -- in bounds for indexing
    have hjlen : j.val < heights.val.length := by omega
    have hvres := index_usize_eq heights j hjlen
    set v : Std.I64 := heights.val[j]'hjlen with hvdef
    have hvbnd := h_bndB j.val hjlen
    have hvval0 : (0:ℤ) ≤ v.val := le_trans (by norm_num) hvbnd.1
    have hvvalB : v.val ≤ B := hvbnd.2
    -- reduce j + 1
    have hj1 : j.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      omega
    have hj1eq : (j + 1#usize : Result (Std.Usize)) = ok (UScalar.ofNatCore (j.val + 1) hj1) :=
      usn_one_add j hj1
    set j1 := UScalar.ofNatCore (j.val + 1) hj1 with hj1def
    have hj1val : j1.val = j.val + 1 := by
      show (UScalar.ofNatCore (j.val + 1) hj1).val = j.val + 1
      rfl
    rcases lt_or_ge prev v with hlt | hge
    · -- v > prev: w = prev
      have hmB : (0:ℤ) ≤ (m:ℤ) * B := mul_nonneg (by positivity) hB
      have htopm : total.val + ((m:ℤ) + 1) * B < 2^63 := by
        have h := htop; push_cast at h; linarith
      have htop' : total.val + prev.val < 2^63 := by
        nlinarith [htopm, hB, hvval0, hprevB, hmB]
      obtain ⟨total1, hadd, haddval⟩ := i64_add_ok total prev htot2 hprev htop'
      have hbody : maximum_sum_of_heights_loop0_loop1.body heights n total prev j
          = ok (cont (total1, prev, j1)) := by
        unfold maximum_sum_of_heights_loop0_loop1.body
        simp only [if_pos hcond, hvres, if_pos hlt, bind_ok, hadd, hj1eq]
      have htoprec : total1.val + (m:ℤ) * B < 2^63 := by
        rw [haddval]; nlinarith [htopm, hvvalB, hprevB, hmB]
      have htotal1_0 : (0:ℤ) ≤ total1.val := by rw [haddval]; omega
      obtain ⟨R, hR, hRle, hRup⟩ := IH total1 prev j1 (by omega) hnlen husize htotal1_0 hprev hprevB htoprec
      have hbc : (fun p => maximum_sum_of_heights_loop0_loop1.body heights n
          p.1 p.2.1 p.2.2) (total, prev, j) = ok (cont (total1, prev, j1)) := by
        show maximum_sum_of_heights_loop0_loop1.body heights n total prev j = _
        rw [hbody]
      refine ⟨R, ?_, ?_, ?_⟩
      · show loop (fun p => maximum_sum_of_heights_loop0_loop1.body heights n
            p.1 p.2.1 p.2.2) (total, prev, j) = ok R
        have hstep := loop_step_cont
          (fun p => maximum_sum_of_heights_loop0_loop1.body heights n p.1 p.2.1 p.2.2)
          (total, prev, j) (total1, prev, j1) hbc
        rw [hstep]; exact hR
      · have : total.val ≤ total1.val := by rw [haddval]; omega
        exact le_trans this hRle
      · -- R ≤ total1 + m*B ≤ total + (m+1)*B
        have hstep : R.val ≤ total1.val + (m:ℤ) * B := hRup
        have htot1 : total1.val = total.val + prev.val := by rw [haddval]
        rw [htot1] at hstep
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [hstep, hB, hprevB]
    · -- v ≤ prev: w = v
      have hmB : (0:ℤ) ≤ (m:ℤ) * B := mul_nonneg (by positivity) hB
      have htopm : total.val + ((m:ℤ) + 1) * B < 2^63 := by
        have h := htop; push_cast at h; linarith
      have htop' : total.val + v.val < 2^63 := by nlinarith [htopm, hB, hvval0, hvvalB]
      obtain ⟨total1, hadd, haddval⟩ := i64_add_ok total v htot2 hvval0 htop'
      have hvprev : ¬ (v > prev) := not_lt.mpr hge
      have hbody : maximum_sum_of_heights_loop0_loop1.body heights n total prev j
          = ok (cont (total1, v, j1)) := by
        unfold maximum_sum_of_heights_loop0_loop1.body
        simp only [if_pos hcond, hvres, if_neg hvprev, bind_ok, hadd, hj1eq]
      have htoprec : total1.val + (m:ℤ) * B < 2^63 := by
        rw [haddval]; nlinarith [htopm, hvvalB, hmB]
      have htotal1_0 : (0:ℤ) ≤ total1.val := by rw [haddval]; omega
      obtain ⟨R, hR, hRle, hRup⟩ := IH total1 v j1 (by omega) hnlen husize htotal1_0 hvval0 hvvalB htoprec
      have hbc : (fun p => maximum_sum_of_heights_loop0_loop1.body heights n
          p.1 p.2.1 p.2.2) (total, prev, j) = ok (cont (total1, v, j1)) := by
        show maximum_sum_of_heights_loop0_loop1.body heights n total prev j = _
        rw [hbody]
      refine ⟨R, ?_, ?_, ?_⟩
      · show loop (fun p => maximum_sum_of_heights_loop0_loop1.body heights n
            p.1 p.2.1 p.2.2) (total, prev, j) = ok R
        have hstep := loop_step_cont
          (fun p => maximum_sum_of_heights_loop0_loop1.body heights n p.1 p.2.1 p.2.2)
          (total, prev, j) (total1, v, j1) hbc
        rw [hstep]; exact hR
      · have : total.val ≤ total1.val := by rw [haddval]; omega
        exact le_trans this hRle
      · -- R ≤ total1 + m*B ≤ total + (m+1)*B
        have hstep : R.val ≤ total1.val + (m:ℤ) * B := hRup
        have htot1 : total1.val = total.val + v.val := by rw [haddval]
        rw [htot1] at hstep
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [hstep, hB, hvvalB]

/-- The outer loop (`loop0`) computes, at each step `p < n`, a value `total1` that is
at least `heights[p]`, and takes the maximum with the accumulated answer. So the final
answer is at least `heights[k]` for every `k < n`, provided the answer starts nonnegative
and the global bounds hold. -/
theorem outer_ge (heights : Slice Std.I64) (B : ℤ) (hB : 0 ≤ B)
    (h_bndB : ∀ (idx : Nat) (h : idx < heights.val.length),
      1 ≤ (heights.val[idx]'h).val ∧ (heights.val[idx]'h).val ≤ B)
    (hnlen : heights.val.length < 2 ^ UScalarTy.Usize.numBits)
    (htopcap : (B : ℤ) + (heights.val.length : ℤ) * B + (heights.val.length : ℤ) * B < 2^63) :
    ∀ (ans : Std.I64) (p : Std.Usize),
      0 ≤ ans.val → ans.val + (heights.val.length : ℤ) * B < 2^63 →
      ∃ R : Std.I64,
        maximum_sum_of_heights_loop0 heights (Slice.len heights) ans p = ok R ∧
        ans.val ≤ R.val ∧
        (∀ k : Nat, p.val ≤ k → ∀ hk : k < heights.val.length,
          (heights.val[k]'hk).val ≤ R.val) := by
  set n := Slice.len heights with hndef
  intro ans p
  generalize hmp : n.val - p.val = M
  induction M using Nat.strong_induction_on generalizing ans p with
  | _ M IH =>
    intro hans0 hantop
    by_cases hpn : p.val < n.val
    · -- one iteration
      have hcond : (p < n) := hpn
      -- in bounds for indexing
      have hplen : p.val < heights.val.length := by
        have : n.val = heights.val.length := by rw [hndef]; rfl
        omega
      have hvres := index_usize_eq heights p hplen
      set peak : Std.I64 := heights.val[p]'hplen with hpeakdef
      -- bounds on peak
      have hpeakbnd := h_bndB p.val hplen
      have hpeak0 : (0:ℤ) ≤ peak.val := le_trans (by norm_num) hpeakbnd.1
      have hpeakB : peak.val ≤ B := hpeakbnd.2
      -- left loop: L ≥ peak
      have hlenB : (heights.val.length : ℤ) * B < 2^63 := by
        nlinarith [htopcap, hB]
      have hleftcap : peak.val + p.val * B < 2^63 := by
        have hple : (p.val : ℤ) ≤ (heights.val.length : ℤ) - 1 := by
          have : p.val < heights.val.length := hplen
          have : (p.val : ℤ) < (heights.val.length : ℤ) := by exact_mod_cast this
          omega
        have hpB : (p.val : ℤ) * B ≤ ((heights.val.length : ℤ) - 1) * B := by
          apply mul_le_mul_of_nonneg_right hple hB
        nlinarith [hpeakB, hpB, hlenB]
      obtain ⟨L, hL, hL1, hL2⟩ := left_loop_bound heights B hB h_bndB p.val peak peak p
        rfl hplen.le hpeak0 hpeak0 hpeakB hleftcap
      -- right loop remaining iterations m_r = n - (p+1)
      have hjp1 : p.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
      have hjp1eq : (p + 1#usize : Result (Std.Usize)) = ok (UScalar.ofNatCore (p.val + 1) hjp1) :=
        usn_one_add p hjp1
      set j1 := UScalar.ofNatCore (p.val + 1) hjp1 with hj1def
      have hj1val : j1.val = p.val + 1 := by
        show (UScalar.ofNatCore (p.val + 1) hjp1).val = p.val + 1
        rfl
      set mr := n.val - (p.val + 1) with hmrdef
      have hjmr : j1.val + mr = n.val := by rw [hj1val, hmrdef]; omega
      have hrightrcap : L.val + mr * B < 2^63 := by
        have hpmr : (p.val : ℤ) + (mr : ℤ) ≤ (n.val : ℤ) := by
          have : p.val + mr ≤ n.val := by omega
          exact_mod_cast this
        have hLle : L.val ≤ B + (p.val : ℤ) * B := by nlinarith [hL2, hpeakB]
        have hmrle : (mr : ℤ) * B ≤ (n.val : ℤ) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast (by omega : mr ≤ n.val)
        have hpBnB : (p.val : ℤ) * B ≤ (n.val : ℤ) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast (by omega : p.val ≤ n.val)
        -- relate n.val to heights.val.length
        have hnlen_eq : (n.val : ℤ) = (heights.val.length : ℤ) := by
          have : n.val = heights.val.length := by rw [hndef]; rfl
          exact_mod_cast this
        have htopcap' : (B : ℤ) + (n.val : ℤ) * B + (n.val : ℤ) * B < 2^63 := by
          rw [hnlen_eq]; exact htopcap
        linarith [htopcap', hLle, hmrle, hpBnB, hB]
      have hnleq : n.val ≤ heights.val.length := by rw [hndef]; rfl
      obtain ⟨R1, hR1, hR1le, hR1ub⟩ :=
        right_loop_bound heights B hB h_bndB n mr L peak j1 hjmr hnleq hnlen
          (le_trans hpeak0 hL1) hpeak0 hpeakB hrightrcap
      -- the next index
      have hj1val' : j1.val = p.val + 1 := hj1val
      -- reduce the outer body one step: ans1 = max(ans, R1)
      have hbody : maximum_sum_of_heights_loop0.body heights n ans p
          = ok (cont ((if R1 > ans then R1 else ans), j1)) := by
        unfold maximum_sum_of_heights_loop0.body
        rw [if_pos hcond]
        simp only [hvres, bind_ok]
        rw [hL]
        simp only [bind_ok]
        rw [hjp1eq]
        simp only [bind_ok]
        rw [hR1]
        simp only [bind_ok]
        split_ifs with hcmp <;> simp only [bind_ok]
      set ans1 : Std.I64 := if R1 > ans then R1 else ans with hans1def
      -- bounds on ans1
      have hans1_0 : (0:ℤ) ≤ ans1.val := by
        rw [hans1def]; split
        · -- ans1 = R1, R1 ≥ L ≥ peak ≥ 0
          exact le_trans (le_trans hpeak0 hL1) hR1le
        · exact hans0
      have hnBcast : (n.val : ℤ) = (p.val : ℤ) + 1 + (mr : ℤ) := by
        have : n.val = p.val + 1 + mr := by omega
        exact_mod_cast this
      have hnlen_eq : (n.val : ℤ) = (heights.val.length : ℤ) := by
        have : n.val = heights.val.length := by rw [hndef]; rfl
        exact_mod_cast this
      have htopcap' : (B : ℤ) + (n.val : ℤ) * B + (n.val : ℤ) * B < 2^63 := by
        rw [hnlen_eq]; exact htopcap
      have hans1_top : ans1.val + (heights.val.length : ℤ) * B < 2^63 := by
        rw [hans1def]
        split
        · -- ans1 = R1, R1 ≤ B + p*B + mr*B ≤ len*B, so R1 + len*B ≤ 2*len*B < 2^63
          have h1 : R1.val ≤ L.val + (mr : ℤ) * B := hR1ub
          have h2 : L.val ≤ peak.val + (p.val : ℤ) * B := hL2
          have h3 : R1.val ≤ B + (p.val : ℤ) * B + (mr : ℤ) * B := by
            nlinarith [h1, h2, hpeakB]
          -- p + mr = len - 1, so p*B + mr*B = (len-1)*B
          have hpmr : (p.val : ℤ) + (mr : ℤ) = (heights.val.length : ℤ) - 1 := by
            have hpn : p.val + mr + 1 = n.val := by omega
            have : (p.val : ℤ) + (mr : ℤ) + 1 = (n.val : ℤ) := by exact_mod_cast hpn
            rw [hnlen_eq] at this; omega
          have hlenB : (heights.val.length : ℤ) * B < 2^63 := by nlinarith [htopcap, hB]
          have hR1len : R1.val ≤ (heights.val.length : ℤ) * B := by
            have hpBmr : (p.val : ℤ) * B + (mr : ℤ) * B = ((heights.val.length : ℤ) - 1) * B := by
              have : ((p.val : ℤ) + (mr : ℤ)) * B = ((heights.val.length : ℤ) - 1) * B := by
                rw [hpmr]
              nlinarith [this]
            nlinarith [h3, hpBmr]
          nlinarith [hR1len, hlenB]
        · -- ans1 = ans, ans + len*B < 2^63 = hantop
          exact hantop
      -- recursive call
      have hm' : n.val - j1.val < M := by rw [hj1val']; omega
      obtain ⟨R2, hR2eq, hR2ge, hR2bound⟩ :=
        IH (n.val - j1.val) hm' ans1 j1 rfl hans1_0 hans1_top
      -- the loop step
      have hloopstep := loop_step_cont
        (fun (ans1, p1) => maximum_sum_of_heights_loop0.body heights n ans1 p1)
        (ans, p) (ans1, j1) hbody
      have hloop_eq : maximum_sum_of_heights_loop0 heights n ans p = ok R2 := by
        rw [show maximum_sum_of_heights_loop0 heights n ans p
              = loop (fun (ans1, p1) => maximum_sum_of_heights_loop0.body heights n ans1 p1)
                  (ans, p) from rfl, hloopstep]
        exact hR2eq
      -- ans.val ≤ R2.val: ans ≤ ans1 ≤ R2
      have hans_le : ans.val ≤ R2.val := by
        have h1 : ans.val ≤ ans1.val := by
          rw [hans1def]; split_ifs with hcmp
          · exact le_of_lt hcmp
          · exact le_refl _
        exact le_trans h1 hR2ge
      refine ⟨R2, hloop_eq, hans_le, ?_⟩
      intro k hpk hk
      by_cases hkp : k = p.val
      · -- k = p: heights[p] = peak ≤ L ≤ R1 ≤ R2
        subst hkp
        have hpeak_le : peak.val ≤ R2.val := by
          have h1 : peak.val ≤ L.val := hL1
          have h2 : L.val ≤ R1.val := hR1le
          have h3 : R1.val ≤ R2.val := by
            have hr1 : R1.val ≤ ans1.val := by
              rw [hans1def]; split_ifs with hcmp
              · exact le_refl _
              · exact not_lt.mp hcmp
            exact le_trans hr1 hR2ge
          exact le_trans (le_trans h1 h2) h3
        have heq : (heights.val[p.val]'hk).val = peak.val := rfl
        rw [heq]; exact hpeak_le
      · -- k > p: use hR2bound
        have hk_ge : j1.val ≤ k := by rw [hj1val']; omega
        exact hR2bound k hk_ge hk
    · -- p.val ≥ n.val: loop returns done ans
      have hbody : maximum_sum_of_heights_loop0.body heights n ans p = ok (done ans) := by
        unfold maximum_sum_of_heights_loop0.body
        have : ¬ (p < n) := by
          intro h; exact absurd (by exact_mod_cast h : p.val < n.val) (by omega)
        rw [if_neg this]
      have hloop : maximum_sum_of_heights_loop0 heights n ans p = ok ans :=
        loop_step_done _ (ans, p) ans hbody
      refine ⟨ans, hloop, le_refl _, ?_⟩
      intro k hpk hk
      exfalso
      have hnlen2 : n.val = heights.val.length := by rw [hndef]; rfl
      omega

end -- Aegis.MaximumSumOfHeights.Eval

/-!
# Specifications of `Aegis.MaximumSumOfHeights.maximum_sum_of_heights`

LeetCode problem `beautiful-towers-i`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.MaximumSumOfHeights

def heightAt (heights : Slice Std.I64) (i : Nat) : ℤ := (heights.val.getD i default).val

def seqAt (b : List ℤ) (i : Nat) : ℤ := b.getD i 0

def IsMountain (b : List ℤ) : Prop :=
  ∃ p : Nat, p < b.length ∧
    (∀ i : Nat, i < p → seqAt b i ≤ seqAt b (i + 1)) ∧
    (∀ i : Nat, p ≤ i → i + 1 < b.length → seqAt b (i + 1) ≤ seqAt b i)

def IsBounded (heights : Slice Std.I64) (lo : ℤ) (b : List ℤ) : Prop :=
  b.length = heights.val.length ∧
    ∀ i : Nat, i < b.length → lo ≤ seqAt b i ∧ seqAt b i ≤ heightAt heights i

def heightsSum (heights : Slice Std.I64) : ℤ := (heights.val.map (fun x => x.val)).sum

def heightsMax (heights : Slice Std.I64) : ℤ :=
  ((heights.val.map (fun x => x.val)).max?).getD 0

def sliceOfList (l : List Std.I64) (h : l.length ≤ Usize.max) : Slice Std.I64 :=
  ⟨l.length, Aeneas.Data.ListN.ListN.fromList l, h⟩

def sliceRev (heights : Slice Std.I64) : Slice Std.I64 :=
  sliceOfList heights.val.reverse (by
    show heights.val.reverse.length ≤ Usize.max
    rw [List.length_reverse]
    simp only [Slice.val, Aeneas.Data.ListN.ListN_length]
    exact heights.bound)

theorem heightAt_eq (heights : Slice Std.I64) (i : Nat) (hi : i < heights.val.length) :
    heightAt heights i = (heights.val[i]'hi).val := by
  simp [heightAt, hi]

theorem seqAt_eq (b : List ℤ) (i : Nat) (hi : i < b.length) : seqAt b i = b[i]'hi := by
  simp [seqAt, hi]

theorem sliceRev_val (heights : Slice Std.I64) :
    (sliceRev heights).val = heights.val.reverse := by
  simp [sliceRev, sliceOfList, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

/-- The function returns a result r, and r is the maximum of the set of all sums Σ_{i=0}^{len(heights)-1} b[i], where b ranges over all integer sequences of length len(heights) satisfying: (a) 0 <= b[i] <= heights[i] for every i with 0 <= i < len(heights); and (b) b is mountain-shaped, meaning there exists an index p with 0 <= p < len(heights) such that b[0] <= b[1] <= ... <= b[p] and b[p] >= b[p+1] >= ... >= b[len(heights)-1].
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_1
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) ∧
      (∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) ∧
      (∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val)) := by
  sorry

/-- The function returns a result r (it does not fail) for every input satisfying the preconditions.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_2
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64, Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64, Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r) := by
  sorry

/-- The function returns a result r and r <= Σ_{i=0}^{len(heights)-1} heights[i].
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_3
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      r.val ≤ heightsSum heights := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      r.val ≤ heightsSum heights) := by
  sorry

/-- The function returns a result r and r >= max{ heights[i] | 0 <= i < len(heights) }.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_4
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights ≤ r.val := by
  classical
  set L := heights.val.length with hLdef
  -- bound on each height value
  have h_bndB : ∀ (idx : Nat) (h : idx < heights.val.length),
      1 ≤ (heights.val[idx]'h).val ∧ (heights.val[idx]'h).val ≤ 1000000000 := by
    intro idx h
    have hb := h_bnd idx h
    have heq : heightAt heights idx = (heights.val[idx]'h).val := heightAt_eq heights idx h
    rw [heq] at hb
    exact hb
  -- length bound in bits
  have hnlen : heights.val.length < 2 ^ UScalarTy.Usize.numBits := by
    have hmax := UScalar.hmax (Slice.len heights)
    show heights.val.length < 2 ^ UScalarTy.Usize.numBits
    exact hmax
  -- capacity bound
  have htopcap : (1000000000 : ℤ) + (heights.val.length : ℤ) * 1000000000 +
      (heights.val.length : ℤ) * 1000000000 < 2^63 := by
    have hlen : (heights.val.length : ℤ) ≤ 1000 := by exact_mod_cast h_len
    nlinarith [hlen, h_len]
  -- apply outer_ge with ans = 0, p = 0
  have h0val : (0#i64 : Std.I64).val = 0 := rfl
  have h0usize : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨R, hRloop, hRge, hRmax⟩ :=
    outer_ge heights 1000000000 (by norm_num) h_bndB hnlen htopcap 0#i64 0#usize
      (by rw [h0val]) (by rw [h0val]; nlinarith [htopcap])
  refine ⟨R, ?_, ?_⟩
  · -- unfold the top-level definition
    show Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok R
    exact hRloop
  · -- heightsMax ≤ R.val
    set l := heights.val.map (fun x => x.val) with hldef
    have hlne : l ≠ [] := by
      intro hnil
      rw [hldef, List.map_eq_nil_iff] at hnil
      exact absurd (List.length_eq_zero_iff.mpr hnil) (by omega)
    -- every element of l is ≤ R.val
    have hall : ∀ b : ℤ, b ∈ l → b ≤ R.val := by
      intro b hb
      rw [hldef, List.mem_map] at hb
      obtain ⟨y, hymem, hyb⟩ := hb
      rw [List.mem_iff_getElem] at hymem
      obtain ⟨k, hk, hky⟩ := hymem
      have hklen : k < heights.val.length := hk
      have hval : (heights.val[k]'hklen).val = b := by
        rw [hky]; exact hyb
      have := hRmax k (by rw [h0usize]; omega) hklen
      rw [hval] at this
      exact this
    -- max? of a nonempty list is some
    have hsome : l.max?.isSome := List.isSome_max?_of_ne_nil hlne
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hsome
    have hMmem : M ∈ l := List.max?_mem hM
    have hmax_eq : heightsMax heights = M := by
      rw [heightsMax, ← hldef, hM]; rfl
    rw [hmax_eq]
    exact hall M hMmem

theorem spec_4_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights ≤ r.val) := by
  sorry

/-- The function returns a result r and r >= len(heights).
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_5
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (heights.val.length : ℤ) ≤ r.val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      (heights.val.length : ℤ) ≤ r.val) := by
  sorry

/-- For every input heights satisfying the preconditions, let r be the result returned on heights and let r_rev be the result returned on the reversed slice rev(heights), where rev(heights)[i] = heights[len(heights)-1-i] for 0 <= i < len(heights). Then both results exist and r = r_rev.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_6
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r r_rev : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights (sliceRev heights) = ok r_rev ∧
      r = r_rev := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r r_rev : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights (sliceRev heights) = ok r_rev ∧
      r = r_rev) := by
  sorry

/-- Let r be the result returned on heights and let r' be the result returned on heights'. Then both results exist and r <= r'.
  Preconditions: heights and heights' are non-empty slices of 64-bit integers with the same length n, n <= 1000, 1 <= heights[i] <= 1000000000 and 1 <= heights'[i] <= 1000000000 for every i with 0 <= i < n, and heights[i] <= heights'[i] for every i with 0 <= i < n. -/
theorem spec_7
    (heights heights' : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_len' : heights'.val.length ≤ 1000)
    (h_same : heights.val.length = heights'.val.length)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000)
    (h_bnd' : ∀ (i : Nat), i < heights'.val.length →
      1 ≤ heightAt heights' i ∧ heightAt heights' i ≤ 1000000000)
    (h_le : ∀ (i : Nat), i < heights.val.length →
      heightAt heights i ≤ heightAt heights' i) :
    ∃ r r' : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights' = ok r' ∧
      r.val ≤ r'.val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (heights heights' : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_len' : heights'.val.length ≤ 1000)
    (h_same : heights.val.length = heights'.val.length)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000)
    (h_bnd' : ∀ (i : Nat), i < heights'.val.length →
      1 ≤ heightAt heights' i ∧ heightAt heights' i ≤ 1000000000)
    (h_le : ∀ (i : Nat), i < heights.val.length →
      heightAt heights i ≤ heightAt heights' i), ∃ r r' : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights' = ok r' ∧
      r.val ≤ r'.val) := by
  sorry

/-- The function returns a result r, and there exists an integer sequence b of length len(heights) such that (a) 0 <= b[i] <= heights[i] for every i with 0 <= i < len(heights), (b) b is mountain-shaped, meaning there exists an index p with 0 <= p < len(heights) such that b[0] <= b[1] <= ... <= b[p] and b[p] >= b[p+1] >= ... >= b[len(heights)-1], and (c) Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_8
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 0 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

/-- The function returns a result r, and for every integer sequence b of length len(heights) satisfying 0 <= b[i] <= heights[i] for every i and being mountain-shaped (there exists p with b[0] <= ... <= b[p] and b[p] >= ... >= b[len(heights)-1]), we have Σ_{i=0}^{len(heights)-1} b[i] <= r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_9
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∀ b : List ℤ, IsBounded heights 0 b → IsMountain b → b.sum ≤ r.val) := by
  sorry

/-- The function returns a result r, and there exist an index p with 0 <= p < len(heights) and an integer sequence b of length len(heights) such that b is mountain-shaped, b[i] <= b[p] for every i with 0 <= i < len(heights), 0 <= b[i] <= heights[i] for every i, b[p] = heights[p], and Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_10
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ (p : Nat) (b : List ℤ),
        p < heights.val.length ∧
        IsMountain b ∧
        (∀ i : Nat, i < heights.val.length → seqAt b i ≤ seqAt b p) ∧
        IsBounded heights 0 b ∧
        seqAt b p = heightAt heights p ∧
        b.sum = r.val := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ (p : Nat) (b : List ℤ),
        p < heights.val.length ∧
        IsMountain b ∧
        (∀ i : Nat, i < heights.val.length → seqAt b i ≤ seqAt b p) ∧
        IsBounded heights 0 b ∧
        seqAt b p = heightAt heights p ∧
        b.sum = r.val) := by
  sorry

/-- The function returns a result r, and there exists an integer sequence b of length len(heights) such that (a) 1 <= b[i] <= heights[i] for every i with 0 <= i < len(heights), (b) b is mountain-shaped, and (c) Σ_{i=0}^{len(heights)-1} b[i] = r.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_11
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 1 b ∧ IsMountain b ∧ b.sum = r.val := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      ∃ b : List ℤ, IsBounded heights 1 b ∧ IsMountain b ∧ b.sum = r.val) := by
  sorry

/-- The function returns a result r and r >= max{ heights[i] | 0 <= i < len(heights) } + len(heights) - 1.
  Preconditions: heights is a non-empty slice of 64-bit integers, len(heights) <= 1000, and for every i with 0 <= i < len(heights), 1 <= heights[i] <= 1000000000. -/
theorem spec_12
    (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000) :
    ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights + (heights.val.length : ℤ) - 1 ≤ r.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (heights : Slice Std.I64)
    (h_pos : 0 < heights.val.length)
    (h_len : heights.val.length ≤ 1000)
    (h_bnd : ∀ (i : Nat), i < heights.val.length →
      1 ≤ heightAt heights i ∧ heightAt heights i ≤ 1000000000), ∃ r : Std.I64,
      Aegis.MaximumSumOfHeights.maximum_sum_of_heights heights = ok r ∧
      heightsMax heights + (heights.val.length : ℤ) - 1 ≤ r.val) := by
  sorry

end AegisSpec.MaximumSumOfHeights
