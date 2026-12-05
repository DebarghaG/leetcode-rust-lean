import Aegis.NumberOfArithmeticSlices.Code.Funs

/-
Proof of `spec_3` (arithmetic-slices).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.NumberOfArithmeticSlices.Dev.ArithSlices

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.NumberOfArithmeticSlices

namespace Dev.ArithSlices

  theorem len_val (s : Slice Std.I64) : (Slice.len s).val = s.val.length :=
    Slice.len_val s

  theorem any_usize_bound (n : Std.Usize) :
      n.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize :=
    UScalar.hmax n

  theorem index_usize_ok (s : Slice Std.I64) (i : Std.Usize) (h : (i:Nat) < s.val.length) :
      Slice.index_usize s i = ok s[i] := by
    unfold Aeneas.Std.Slice.index_usize
    have key : s[i]? = some s[i] := List.getElem?_eq_getElem h
    rw [key]

  theorem i64_add_ok (x y : Std.I64)
      (hx1 : -(10^18) ≤ x.val) (hx2 : x.val ≤ 10^18)
      (hy1 : -(10^18) ≤ y.val) (hy2 : y.val ≤ 10^18) :
      x + y = ok (Std.I64.ofIntCore (x.val + y.val) (by
        have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
        rw [hb]
        constructor <;> norm_num <;> omega)) := by
    have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
    have hcond : (decide (-(2 ^ (64 - 1)) ≤ (x.val + y.val) ∧ (x.val + y.val) < 2 ^ (64 - 1)) : Bool) = true := by
      rw [decide_eq_true_iff]; constructor <;> norm_num <;> omega
    show Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 (x.val + y.val) = _
    unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      Aeneas.Std.IScalar.check_bounds
    rw [dite_eq_left (by rw [hb]; exact hcond)]
    rfl

theorem i64_ofIntCore_val (v : Int) (h : -2 ^ (IScalarTy.I64.numBits - 1) ≤ v ∧ v < 2 ^ (IScalarTy.I64.numBits - 1))
    (hv : 0 ≤ v) :
    (Std.I64.ofIntCore v h).val = v := by
  have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
  have hb2 : (2 ^ (IScalarTy.I64.numBits) : Int) = 18446744073709551616 := by rw [hb]; norm_num
  have hvneg : -(9223372036854775808 : Int) ≤ v := by
    have := h.1; rw [hb] at this; norm_num at this; omega
  have hvup : v < (9223372036854775808 : Int) := by
    have := h.2; rw [hb] at this; norm_num at this; omega
  show ((Std.I64.ofIntCore v h).bv).toInt = v
  have hmod : v % (2 ^ (Aeneas.Std.IScalarTy.I64.numBits) : Int) = v := by
    rw [hb2]
    apply Int.emod_eq_of_lt hv (lt_trans hvup (by norm_num))
  have hbv : (Std.I64.ofIntCore v h).bv.toNat = (v % (2 ^ (Aeneas.Std.IScalarTy.I64.numBits) : Int)).toNat := rfl
  have htoNat : (Std.I64.ofIntCore v h).bv.toInt = (Std.I64.ofIntCore v h).bv.toNat := by
    apply BitVec.toInt_eq_toNat_of_lt
    rw [hbv, hmod]
    have hvtn : v.toNat = v.toNat := rfl
    have hlt : v.toNat < 9223372036854775808 := by
      have : (v.toNat : Int) = v := Int.toNat_of_nonneg hv
      omega
    rw [hb]; omega
  rw [htoNat, hbv, hmod]
  omega

theorem usize_sub_ok (x y : Std.Usize) (hle : (y:Nat) ≤ (x:Nat))
      (hlt : (x:Nat) < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
      ∃ z : Std.Usize, x - y = ok z ∧ z.val = x.val - y.val := by
    have hsub : x - y = Aeneas.Std.UScalar.sub (ty := Aeneas.Std.UScalarTy.Usize) x y := rfl
    rw [hsub, Aeneas.Std.UScalar.sub]
    rw [if_neg (by simpa using Nat.not_lt.mpr hle)]
    refine ⟨⟨(x.val - y.val) % 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize, ?_⟩, rfl, ?_⟩
    · exact Nat.mod_lt _ (by positivity)
    · exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt)

  theorem usize_add_ok (x y : Std.Usize)
    (hlt : (x.val + y.val) < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    ∃ z : Std.Usize, x + y = ok z ∧ z.val = x.val + y.val := by
    have hadd : x + y = Aeneas.Std.UScalar.add (ty := Aeneas.Std.UScalarTy.Usize) x y := rfl
    have hkey : Aeneas.Std.UScalar.add (ty := Aeneas.Std.UScalarTy.Usize) x y
        = ok (⟨x.val + y.val, hlt⟩ : Std.Usize) := by
      show Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalarTy.Usize (x.val + y.val) = _
      unfold Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
        Aeneas.Std.UScalar.check_bounds
        Aeneas.Std.UScalar.ofNatCore Result.ofOption
      have hcond : (decide ((x.val + y.val) < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) : Bool) = true := by
        rw [decide_eq_true_iff]; exact hlt
      rw [dite_eq_left hcond]
    rw [hadd, hkey]
    exact ⟨⟨x.val + y.val, hlt⟩, rfl, rfl⟩

  theorem i64_sub_ok (x y : Std.I64)
      (hx1 : -(10^18) ≤ x.val) (hx2 : x.val ≤ 10^18)
      (hy1 : -(10^18) ≤ y.val) (hy2 : y.val ≤ 10^18) :
      x - y = ok (Std.I64.ofIntCore (x.val - y.val) (by
        have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
        rw [hb]; constructor <;> norm_num <;> omega)) := by
    have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
    show Aeneas.Std.IScalar.sub x y = _
    unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
      Aeneas.Std.IScalar.check_bounds
    have hcond : (decide (-(2 ^ (64 - 1)) ≤ (x.val - y.val) ∧ (x.val - y.val) < 2 ^ (64 - 1)) : Bool) = true := by
      rw [decide_eq_true_iff]; constructor <;> norm_num <;> omega
    rw [dite_eq_left (by rw [hb]; exact hcond)]
    rfl

/-- `tri` as used in the bound: `(t:T).val ≤ tri` where `tri k = k*(k-1)/2`. -/
def tri (t : Nat) : Int := ((t : Int) * ((t : Int) - 1)) / 2

theorem tri_nonneg (t : Nat) : 0 ≤ tri t := by
  unfold tri
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; norm_num
  · have : (1 : Int) ≤ (t : Int) := by exact_mod_cast h
    have hp : (0 : Int) ≤ (t : Int) - 1 := by omega
    have : (0 : Int) ≤ (t : Int) * ((t : Int) - 1) := by positivity
    omega

theorem usize_sub_one_ok (i : Std.Usize) (h : 1 ≤ i.val)
    (hlt : i.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    ∃ z, i - 1#usize = ok z ∧ z.val = i.val - 1 := by
  refine usize_sub_ok i (1#usize) ?_ hlt
  show (1#usize).val ≤ i.val; rw [show (1#usize).val = 1 from by decide]; exact h

theorem usize_sub_two_ok (i : Std.Usize) (h : 2 ≤ i.val)
    (hlt : i.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    ∃ z, i - 2#usize = ok z ∧ z.val = i.val - 2 := by
  refine usize_sub_ok i (2#usize) ?_ hlt
  show (2#usize).val ≤ i.val; rw [show (2#usize).val = 2 from by decide]; exact h

theorem usize_add_one_ok (i : Std.Usize)
    (hlt : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize) :
    ∃ z, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
  refine usize_add_ok i (1#usize) ?_
  show i.val + (1#usize).val < _; rw [show (1#usize).val = 1 from by decide]; exact hlt

theorem body_step (nums : Slice Std.I64) (n : Std.Usize) (t c : Std.I64) (i : Std.Usize)
    (hn : n.val = nums.val.length) (h2 : 2 ≤ i.val) (hlt : i.val < n.val)
    (hc : 0 ≤ c.val) (hci : c.val ≤ i.val - 2)
    (ht : 0 ≤ t.val) (hti : t.val ≤ tri (i.val - 1))
    (hbits : i.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)
    (hbits1 : i.val + 1 < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)
    (hbound : i.val ≤ 5000)
    (harr : ∀ j : Nat, (hj : j < nums.val.length) →
      -(1000 : Int) ≤ (nums.val[j]).val ∧ (nums.val[j]).val ≤ 1000) :
    ∃ (t' c' : Std.I64) (i' : Std.Usize),
      Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices_loop.body nums n t c i
        = ok (ControlFlow.cont (α := Std.I64 × Std.I64 × Std.Usize) (β := Std.I64)
            (t', c', i')) ∧
      i'.val = i.val + 1 ∧
      0 ≤ c'.val ∧ c'.val ≤ i.val - 1 ∧ 0 ≤ t'.val ∧ t'.val ≤ tri i.val := by
  have hilt : i.val < nums.val.length := by rw [← hn]; exact hlt
  have hb1 : (1 : Nat) ≤ i.val := by omega
  have hb2 : (2 : Nat) ≤ i.val := by omega
  have hpos : (0 : Nat) < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize :=
    pow_pos (by norm_num) _
  -- concrete operation results
  have e1 : nums.index_usize i = ok nums[i] := index_usize_ok nums i hilt
  obtain ⟨z1, hz1eq, hz1val⟩ := usize_sub_one_ok i hb1 hbits
  obtain ⟨z2, hz2eq, hz2val⟩ := usize_sub_two_ok i hb2 hbits
  have e2 : i - 1#usize = ok z1 := hz1eq
  have e3 : i - 2#usize = ok z2 := hz2eq
  have ei1 : nums.index_usize z1 = ok nums[z1] :=
    index_usize_ok _ _ (by show z1.val < nums.val.length; rw [hz1val]; omega)
  have ei2 : nums.index_usize z2 = ok nums[z2] :=
    index_usize_ok _ _ (by show z2.val < nums.val.length; rw [hz2val]; omega)
  -- bounds on arithmetic values
  have hsmall_c : c.val ≤ i.val := by omega
  have hsmall_t : t.val ≤ tri (i.val - 1) := hti
  -- the i+1 operation
  obtain ⟨z7, hz7eq, hz7val⟩ := usize_add_one_ok i (by
    show i.val + (1#usize).val < _; rw [show (1#usize).val = 1 from by decide]; exact hbits1)
  have e7 : i + 1#usize = ok z7 := hz7eq
  -- I64 arithmetic bounds: all values stay small (< 10^18)
  have htub : t.val ≤ tri (i.val - 1) := hti
  have htri_bound : tri (i.val - 1) ≤ 10^18 := by
    unfold tri
    set k : Int := ((i.val - 1 : Nat) : Int) with hk
    have h1 : k ≤ 5000 := by rw [hk]; exact_mod_cast (by omega : (i.val - 1 : Nat) ≤ 5000)
    have h0 : (0 : Int) ≤ k := by rw [hk]; positivity
    have hprod : k * (k - 1) ≤ 25000000 := by nlinarith [h0, h1]
    have hprod0 : (0 : Int) ≤ k * (k - 1) := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; ring_nf; norm_num
      · have : (0 : Int) ≤ k - 1 := by omega
        positivity
    have : k * (k - 1) / 2 ≤ k * (k - 1) := by omega
    omega
  have hcub : c.val ≤ 10^18 := by omega
  have hcub' : c.val + 1 ≤ 10^18 := by omega
  have hcub'' : -(10^18) ≤ c.val + 1 := by omega
  have hclb : -(10^18) ≤ c.val := by omega
  have hclb' : -(10^18) ≤ c.val + 1 := by omega
  have htub2 : t.val ≤ 10^18 := le_trans htub htri_bound
  have htub_lb : -(10^18) ≤ t.val := by omega
  -- element bounds for the sub operations (Usize-indexed, matching the body)
  have hA : -(1000 : Int) ≤ (nums[i]).val ∧ (nums[i]).val ≤ 1000 :=
    harr i.val hilt
  have hB : -(1000 : Int) ≤ (nums[z1]).val ∧ (nums[z1]).val ≤ 1000 :=
    harr z1.val (by show z1.val < nums.val.length; rw [hz1val]; omega)
  have hC : -(1000 : Int) ≤ (nums[z2]).val ∧ (nums[z2]).val ≤ 1000 :=
    harr z2.val (by show z2.val < nums.val.length; rw [hz2val]; omega)
  -- the two I64 subtractions (diffs)
  have ed1 := i64_sub_ok (nums[i]) (nums[z1])
      (show -(10^18) ≤ (nums[i]).val by have := hA; omega)
      (show (nums[i]).val ≤ 10^18 by have := hA; omega)
      (show -(10^18) ≤ (nums[z1]).val by have := hB; omega)
      (show (nums[z1]).val ≤ 10^18 by have := hB; omega)
  have ed2 := i64_sub_ok (nums[z1]) (nums[z2])
      (show -(10^18) ≤ (nums[z1]).val by have := hB; omega)
      (show (nums[z1]).val ≤ 10^18 by have := hB; omega)
      (show -(10^18) ≤ (nums[z2]).val by have := hC; omega)
      (show (nums[z2]).val ≤ 10^18 by have := hC; omega)
  -- the two I64 adds in the equal branch
  have ec := i64_add_ok c (1#i64) hclb hcub (by norm_num) (by norm_num)
  have hone : ((1#i64).val : Int) = 1 := by norm_num
  have hcb : (0 : Int) ≤ c.val + (1#i64).val := by
    have : (0 : Int) ≤ c.val := hc
    have : (0 : Int) ≤ (1#i64).val := by norm_num
    omega
  have hb64 : Aeneas.Std.IScalarTy.I64.numBits = 64 := by decide
  have hbp : -2 ^ (IScalarTy.I64.numBits - 1) ≤ c.val + (1#i64).val ∧
      c.val + (1#i64).val < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have hval : (2 : Int) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      rw [hb64]; norm_num
    rw [hval, hone]; constructor <;> omega
  have etval : (Std.I64.ofIntCore (c.val + (1#i64).val) hbp).val = c.val + (1#i64).val :=
    i64_ofIntCore_val _ _ hcb
  have hx2 : t.val ≤ 10^18 := htub2
  have hy1 : -(10^18) ≤ (Std.I64.ofIntCore (c.val + (1#i64).val) hbp).val := by
    have := etval; have := hone; omega
  have hy2 : (Std.I64.ofIntCore (c.val + (1#i64).val) hbp).val ≤ 10^18 := by
    have := etval; have := hone; omega
  -- bounds on the total value t.val + (c.val + 1)
  have htb : -2 ^ (IScalarTy.I64.numBits - 1) ≤ t.val + (c.val + (1#i64).val) ∧
      t.val + (c.val + (1#i64).val) < 2 ^ (IScalarTy.I64.numBits - 1) := by
    have hval : (2 : Int) ^ (IScalarTy.I64.numBits - 1) = 9223372036854775808 := by
      rw [hb64]; norm_num
    rw [hval, hone]; constructor <;> omega
  have et2val : (Std.I64.ofIntCore (t.val + (c.val + (1#i64).val)) htb).val
      = t.val + (c.val + (1#i64).val) := i64_ofIntCore_val _ _ (by omega)
  have htri_succ : tri (i.val - 1) + ((i.val - 1 : Nat) : Int) = tri i.val := by
    have h1 : 1 ≤ i.val := by omega
    obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
    have key : ∀ k : Nat, tri (k + 1 - 1) + ((k + 1 - 1 : Nat) : Int) = tri (k + 1) := by
      intro k
      unfold tri
      simp only [Nat.add_sub_cancel]
      push_cast
      ring_nf
      omega
    rw [hm]
    exact key m
  have htri_le : tri (i.val - 1) ≤ tri i.val := by omega
  -- result of the `current + 1` operation in the body
  set c' : Std.I64 := Std.I64.ofIntCore (c.val + (1#i64).val) hbp with hc'def
  have hc'val : c'.val = c.val + (1#i64).val :=
    i64_ofIntCore_val _ _ hcb
  -- result of the `t + c'` operation in the body
  set t' : Std.I64 := Std.I64.ofIntCore (t.val + c'.val) (by
    constructor
    · have := hc'val; have := htub_lb; have := hcb; omega
    · have := hc'val; have := htub2; have := hy2; omega) with ht'def
  have ht'val : t'.val = t.val + c'.val := i64_ofIntCore_val _ _ (by omega)
  -- the monadic add `t + c'` computes to `ok t'`
  have hadd : t + c' = ok t' := i64_add_ok t c' htub_lb hx2 hy1 hy2
  unfold Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices_loop.body
  simp only [e1, e2, e3, ei1, ei2, e7, ed1, ed2, ec, Std.pure_bind]
  split_ifs with hIn hcond
  · -- equal branch: diff1 = diff2, total' = t+c', current' = c'
    refine ⟨t', c', z7, ?_, hz7val, ?_, ?_, ?_, ?_⟩
    · -- body equation: reduce the monadic add, then binds
      simp only [hadd, Std.pure_bind]
      rfl
    · -- 0 ≤ c'.val
      rw [hc'val]; omega
    · -- c'.val ≤ i.val
      rw [hc'val]; have := hone; omega
    · -- 0 ≤ t'.val
      rw [ht'val]; have := hone; omega
    · -- t'.val ≤ tri i.val
      rw [ht'val]; have := hone; omega
  · -- else branch: diff1 ≠ diff2, total' = t, current' = 0
    refine ⟨t, 0#i64, z7, ?_, hz7val, ?_, ?_, ?_, ?_⟩
    · -- body equation
      simp only [Std.pure_bind]
      rfl
    · -- 0 ≤ 0
      norm_num
    · -- 0 ≤ i.val - 1
      rw [show (0#i64).val = 0 from by decide]; omega
    · -- 0 ≤ t
      exact ht
    · -- t ≤ tri i.val
      exact le_trans hti htri_le
  · -- impossible: i < n but ¬ i < n
    exact absurd hlt hIn

/-- Invariant preserved across loop iterations. -/
def LoopInv (nums : Slice Std.I64) (t c : Std.I64) (i : Std.Usize) : Prop :=
  0 ≤ c.val ∧ c.val ≤ i.val - 2 ∧ 0 ≤ t.val ∧ t.val ≤ tri (i.val - 1)

/-- The loop, started from an invariant state with `i.val + k = n.val`, terminates
    with a total bounded by `tri (n.val - 1)`. -/
theorem loop_bound (nums : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = nums.val.length)
    (hbitsLt : n.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)
    (hboundN : n.val ≤ 5000)
    (harr : ∀ j : Nat, (hj : j < nums.val.length) →
      -(1000 : Int) ≤ (nums.val[j]).val ∧ (nums.val[j]).val ≤ 1000) :
    ∀ (k : Nat) (t c : Std.I64) (i : Std.Usize),
      LoopInv nums t c i → 2 ≤ i.val → i.val + k = n.val →
      ∃ t', number_of_arithmetic_slices_loop nums n t c i = ok t' ∧ t'.val ≤ tri (n.val - 1) := by
  intro k
  induction k with
  | zero =>
    intro t c i hInv hi2 hk
    -- i.val = n.val, loop terminates immediately
    obtain ⟨hc, hci, ht, hti⟩ := hInv
    have hnot : ¬ (i.val < n.val) := by omega
    -- unfold loop one step
    unfold number_of_arithmetic_slices_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    -- body reduces to done t since ¬ i<n
    have hbody : number_of_arithmetic_slices_loop.body nums n t c i = ok (ControlFlow.done t) := by
      unfold Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices_loop.body
      rw [if_neg (by simpa using hnot)]
    rw [hbody]
    refine ⟨t, ?_, ?_⟩
    · simp only [Std.pure_bind]
    -- t.val ≤ tri (n.val - 1)
    · have : tri (i.val - 1) = tri (n.val - 1) := by
        have : i.val - 1 = n.val - 1 := by omega
        rw [this]
      rw [← this]; exact hti
  | succ k ih =>
    intro t c i hInv hi2 hk
    obtain ⟨hc, hci, ht, hti⟩ := hInv
    have hlt : i.val < n.val := by omega
    have hstep := body_step nums n t c i hn hi2 hlt hc hci ht hti
      (by omega) (by omega) (by omega) harr
    obtain ⟨t', c', i', hbeq, hi', hc', hci', ht', hti'⟩ := hstep
    -- invariant for the next state
    have hci'' : c'.val ≤ i'.val - 2 := by omega
    have htri_eq : tri (i'.val - 1) = tri i.val := by
      have : i'.val - 1 = i.val := by omega
      rw [this]
    have hti'' : t'.val ≤ tri (i'.val - 1) := by rw [htri_eq]; exact hti'
    have hInvNext : LoopInv nums t' c' i' :=
      ⟨hc', hci'', ht', hti''⟩
    have hi2Next : 2 ≤ i'.val := by omega
    have hkNext : i'.val + k = n.val := by omega
    have := ih t' c' i' hInvNext hi2Next hkNext
    obtain ⟨tf, htf, htfb⟩ := this
    refine ⟨tf, ?_, htfb⟩
    -- loop result = body result then recurse
    unfold number_of_arithmetic_slices_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbeq]
    simp only [Std.pure_bind]
    exact htf

/-- The loop result is nonnegative. -/
theorem loop_nonneg (nums : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = nums.val.length)
    (hbitsLt : n.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize)
    (hboundN : n.val ≤ 5000)
    (harr : ∀ j : Nat, (hj : j < nums.val.length) →
      -(1000 : Int) ≤ (nums.val[j]).val ∧ (nums.val[j]).val ≤ 1000) :
    ∀ (k : Nat) (t c : Std.I64) (i : Std.Usize),
      LoopInv nums t c i → 2 ≤ i.val → i.val + k = n.val →
      ∃ t', number_of_arithmetic_slices_loop nums n t c i = ok t' ∧ 0 ≤ t'.val := by
  intro k
  induction k with
  | zero =>
    intro t c i hInv hi2 hk
    obtain ⟨hc, hci, ht, hti⟩ := hInv
    have hnot : ¬ (i.val < n.val) := by omega
    unfold number_of_arithmetic_slices_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    have hbody : number_of_arithmetic_slices_loop.body nums n t c i = ok (ControlFlow.done t) := by
      unfold Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices_loop.body
      rw [if_neg (by simpa using hnot)]
    rw [hbody]
    refine ⟨t, ?_, ht⟩
    simp only [Std.pure_bind]
  | succ k ih =>
    intro t c i hInv hi2 hk
    obtain ⟨hc, hci, ht, hti⟩ := hInv
    have hlt : i.val < n.val := by omega
    have hstep := body_step nums n t c i hn hi2 hlt hc hci ht hti
      (by omega) (by omega) (by omega) harr
    obtain ⟨t', c', i', hbeq, hi', hc', hci', ht', hti'⟩ := hstep
    have hInvNext : LoopInv nums t' c' i' :=
      ⟨hc', by omega, ht', by
        have htri_eq : tri (i'.val - 1) = tri i.val := by
          have : i'.val - 1 = i.val := by omega
          rw [this]
        rw [htri_eq]; exact hti'⟩
    have hi2Next : 2 ≤ i'.val := by omega
    have hkNext : i'.val + k = n.val := by omega
    obtain ⟨tf, htf, htfb⟩ := ih t' c' i' hInvNext hi2Next hkNext
    refine ⟨tf, ?_, htfb⟩
    unfold number_of_arithmetic_slices_loop
    rw [Aeneas.Std.loop.eq_1]
    dsimp only
    rw [hbeq]
    simp only [Std.pure_bind]
    exact htf

/-- Observation at level 1 of `ITree.ret a` recovers the leaf node `ITreeF.ret a`. -/
theorem approx_one_ret (a : Std.I64) :
    (Data.Coinductive.ITree.ret a :
        Data.Coinductive.ITree RustEffect Std.I64).approx 1
      = Data.Coinductive.ITreeF.ret a := rfl

/-- `ok` is injective on `Std.I64`. -/
theorem ok_injective {a b : Std.I64}
    (h : (ok a : Result Std.I64) = ok b) : a = b := by
  unfold Aeneas.Std.Result.ok Result at h
  have h1 := congrArg
    (fun t : Data.Coinductive.CoInd (Data.Coinductive.ITreeF RustEffect Std.I64) =>
      t.approx 1) h
  simp only [approx_one_ret] at h1
  injection h1 with h

end Dev.ArithSlices

end -- Aegis.NumberOfArithmeticSlices.Dev.ArithSlices

/-!
# Specifications of `Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices`

LeetCode problem `arithmetic-slices`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.NumberOfArithmeticSlices



  def Values (nums : Slice Std.I64) : List Int := nums.val.map (fun x => x.val)

  def ValidInput (nums : Slice Std.I64) : Prop :=
    1 ≤ nums.val.length ∧ nums.val.length ≤ 5000 ∧
      ∀ i (h : i < nums.val.length), -1000 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 1000

  def diffsOf (a : List Int) : List Int := (a.zip a.tail).map (fun p => p.2 - p.1)

  def IsArithProg (l : List Int) : Prop := (diffsOf l).Pairwise (fun x y => x = y)

  def ArithWindow (a : List Int) (i j : Nat) : Prop :=
    i + 2 ≤ j ∧ j < a.length ∧ IsArithProg ((a.drop i).take (j + 1 - i))

  instance decidableIsArithProg (l : List Int) : Decidable (IsArithProg l) :=
    inferInstanceAs (Decidable ((diffsOf l).Pairwise (fun x y => x = y)))

  instance decidableArithWindow (a : List Int) (i j : Nat) : Decidable (ArithWindow a i j) :=
    inferInstanceAs
      (Decidable (i + 2 ≤ j ∧ j < a.length ∧ IsArithProg ((a.drop i).take (j + 1 - i))))

  def arithPairCount (a : List Int) : Nat :=
    (((Finset.range a.length).product (Finset.range a.length)).filter
      (fun p : Nat × Nat => ArithWindow a p.1 p.2)).card

  def tri (t : Nat) : Int := ((t : Int) * ((t : Int) - 1)) / 2

  def closeBlock (cur : List Int) (done : List (List Int)) : List (List Int) :=
    cur.reverse :: done

  def runsAux : List Int → List Int → List (List Int) → List (List Int)
    | [], cur, done => closeBlock cur done
    | d :: ds, [], done => runsAux ds [d] done
    | d :: ds, c :: cur, done =>
        if d = c then runsAux ds (d :: c :: cur) done
        else runsAux ds [d] (closeBlock (c :: cur) done)

  def runs (l : List Int) : List (List Int) :=
    match l with
    | [] => []
    | d :: ds => (runsAux ds [d] []).reverse

  def blockSum (a : List Int) : Int :=
    ((runs (diffsOf a)).map (fun b => tri b.length)).sum

  /-- Let n = len(nums). Let C be the number of ordered pairs (i,j) of integers such that 0 <= i, i+2 <= j < n, and for every k with i <= k < j-1, nums[k+1]-nums[k] = nums[k+2]-nums[k+1]. Whenever the function returns a result r, r = C.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_1 (nums : Slice Std.I64) (hpre : ValidInput nums) :
      ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
        r.val = (arithPairCount (Values nums) : Int) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums), ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
          r.val = (arithPairCount (Values nums) : Int)) := by
    sorry

  /-- For every input nums satisfying the preconditions, the function returns a result (it does not fail, panic, or overflow).
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_2 (nums : Slice Std.I64) (hpre : ValidInput nums) :
      ∃ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums), ∃ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r) := by
    sorry

  /-- Let n = len(nums). Whenever the function returns a result r, 0 <= r <= (n-1)*(n-2)/2.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_3 (nums : Slice Std.I64) (hpre : ValidInput nums) :
      ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
        0 ≤ r.val ∧ r.val ≤ tri (nums.val.length - 1) := by
    intro r hr
    obtain ⟨hlen1, hlen5000, harr⟩ := hpre
    set n : Std.Usize := Slice.len nums with hn_def
    have hnlen : n.val = nums.val.length := Dev.ArithSlices.len_val nums
    unfold Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices at hr
    by_cases h3 : n < 3#usize
    · -- small input: result is `ok 0`
      rw [if_pos h3] at hr
      -- hr : (ok (0 : Std.I64) : Result Std.I64) = ok r
      have hr0 : (0#i64) = r := Dev.ArithSlices.ok_injective hr
      subst hr0
      refine ⟨?_, ?_⟩
      · show (0:ℤ) ≤ (0#i64).val; decide
      exact Dev.ArithSlices.tri_nonneg _
    · -- large input: run the loop
      rw [if_neg h3] at hr
      -- bounds
      have hbitsLt : n.val < 2 ^ Aeneas.Std.UScalarTy.numBits Aeneas.Std.UScalarTy.Usize :=
        Dev.ArithSlices.any_usize_bound n
      have hboundN : n.val ≤ 5000 := by rw [hnlen]; exact hlen5000
      have harr' : ∀ j : Nat, (hj : j < nums.val.length) →
          -(1000 : Int) ≤ (nums.val[j]).val ∧ (nums.val[j]).val ≤ 1000 := harr
      have hn3 : 3 ≤ n.val := by
        have : ¬ (n.val < 3) := fun hc => h3 (by exact_mod_cast hc)
        omega
      have hval2 : (2#usize).val = 2 := by decide
      -- initial invariant: t = c = 0, i = 2
      have hInv : Dev.ArithSlices.LoopInv nums (0#i64) (0#i64) (2#usize) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · show (0:ℤ) ≤ (0#i64).val; decide
        · show (0#i64).val ≤ (2#usize).val - 2; rw [hval2]; decide
        · show (0:ℤ) ≤ (0#i64).val; decide
        · have : (0#i64).val ≤ Dev.ArithSlices.tri ((2#usize).val - 1) := by
            rw [hval2]; exact Dev.ArithSlices.tri_nonneg _
          exact this
      have hi2 : (2 : Nat) ≤ (2#usize).val := by decide
      have hk : (2#usize).val + (n.val - 2) = n.val := by rw [hval2]; omega
      obtain ⟨t', heq, htb⟩ :=
        Dev.ArithSlices.loop_bound nums n hnlen hbitsLt hboundN harr'
          (n.val - 2) (0#i64) (0#i64) (2#usize) hInv hi2 hk
      -- heq : loop ... = ok t', and hr : loop ... = ok r
      have hrt : r = t' := Dev.ArithSlices.ok_injective (by rw [← hr, heq])
      have hnn : 0 ≤ t'.val := by
        obtain ⟨tf, htf, htfb⟩ :=
          Dev.ArithSlices.loop_nonneg nums n hnlen hbitsLt hboundN harr'
            (n.val - 2) (0#i64) (0#i64) (2#usize) hInv hi2 hk
        have : t' = tf := Dev.ArithSlices.ok_injective (by rw [← heq, htf])
        rw [this]; exact htfb
      subst hrt
      refine ⟨?_, ?_⟩
      · exact hnn
      rw [hnlen] at htb
      exact htb

  theorem spec_3_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums), ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
          0 ≤ r.val ∧ r.val ≤ tri (nums.val.length - 1)) := by
    sorry

  /-- Let n = len(nums). Whenever the function returns a result r, r > 0 if and only if there exists an integer i such that 0 <= i < n-2 and nums[i+1]-nums[i] = nums[i+2]-nums[i+1].
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_4 (nums : Slice Std.I64) (hpre : ValidInput nums) :
      ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
        (0 < r.val ↔
          ∃ i, ∃ (hi : i < nums.val.length - 2),
            (nums.val[i+1]).val - (nums.val[i]).val
              = (nums.val[i+2]).val - (nums.val[i+1]).val) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums), ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
          (0 < r.val ↔
            ∃ i, ∃ (hi : i < nums.val.length - 2),
              (nums.val[i+1]).val - (nums.val[i]).val
                = (nums.val[i+2]).val - (nums.val[i+1]).val)) := by
    sorry

  /-- Let n = len(nums), and for 0 <= k < n-1 let d[k] = nums[k+1]-nums[k]. Partition the index set {0,1,...,n-2} (empty when n=1) into its unique maximal contiguous blocks B such that all d[k] for k in B are equal and adjacent blocks have different d-values. For a block B let t = |B|. Whenever the function returns a result r, r = sum over all such blocks B of t*(t-1)/2.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_5 (nums : Slice Std.I64) (hpre : ValidInput nums) :
      ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
        r.val = blockSum (Values nums) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums), ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
          r.val = blockSum (Values nums)) := by
    sorry

  /-- For every slice b satisfying 1 <= len(b) <= 5000 and -1000 <= b[i] <= 1000 for all i, if len(b)=len(nums) and b[i]=nums[len(nums)-1-i] for every i with 0 <= i < len(nums), then whenever the function returns q on nums and q_b on b, q = q_b.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_6 (nums : Slice Std.I64) (hpre : ValidInput nums)
      (b : Slice Std.I64) (hb : ValidInput b)
      (hlen : b.val.length = nums.val.length)
      (hrev : ∀ i (h : i < nums.val.length),
        (b.val[i]).val = (nums.val[nums.val.length - 1 - i]).val) :
      ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
        Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
          q.val = qb.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums)
        (b : Slice Std.I64) (hb : ValidInput b)
        (hlen : b.val.length = nums.val.length)
        (hrev : ∀ i (h : i < nums.val.length),
          (b.val[i]).val = (nums.val[nums.val.length - 1 - i]).val), ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
          Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
            q.val = qb.val) := by
    sorry

  /-- For every integer c and every slice b satisfying 1 <= len(b) <= 5000 and -1000 <= b[i] <= 1000 for all i, if len(b)=len(nums) and b[i]=nums[i]+c for every i with 0 <= i < len(nums) (integer addition), then whenever the function returns q on nums and q_b on b, q = q_b.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_7 (nums : Slice Std.I64) (hpre : ValidInput nums) (c : Int)
      (b : Slice Std.I64) (hb : ValidInput b)
      (hlen : b.val.length = nums.val.length)
      (hadd : ∀ i (h : i < nums.val.length), (b.val[i]).val = (nums.val[i]).val + c) :
      ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
        Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
          q.val = qb.val := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums) (c : Int)
        (b : Slice Std.I64) (hb : ValidInput b)
        (hlen : b.val.length = nums.val.length)
        (hadd : ∀ i (h : i < nums.val.length), (b.val[i]).val = (nums.val[i]).val + c), ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
          Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
            q.val = qb.val) := by
    sorry

  /-- For every integer c with c != 0 and every slice b satisfying 1 <= len(b) <= 5000 and -1000 <= b[i] <= 1000 for all i, if len(b)=len(nums) and b[i]=c*nums[i] for every i with 0 <= i < len(nums) (integer multiplication), then whenever the function returns q on nums and q_b on b, q = q_b.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_8 (nums : Slice Std.I64) (hpre : ValidInput nums) (c : Int) (hc : c ≠ 0)
      (b : Slice Std.I64) (hb : ValidInput b)
      (hlen : b.val.length = nums.val.length)
      (hmul : ∀ i (h : i < nums.val.length), (b.val[i]).val = c * (nums.val[i]).val) :
      ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
        Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
          q.val = qb.val := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums) (c : Int) (hc : c ≠ 0)
        (b : Slice Std.I64) (hb : ValidInput b)
        (hlen : b.val.length = nums.val.length)
        (hmul : ∀ i (h : i < nums.val.length), (b.val[i]).val = c * (nums.val[i]).val), ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
          Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
            q.val = qb.val) := by
    sorry

  /-- For every slice b satisfying 1 <= len(b) <= 5000 and -1000 <= b[i] <= 1000 for all i, if len(b) <= len(nums) and b[i]=nums[i] for every i with 0 <= i < len(b), then whenever the function returns q on nums and q_b on b, q >= q_b.
    Preconditions: 1 <= len(nums) <= 5000, and for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000. -/
  theorem spec_9 (nums : Slice Std.I64) (hpre : ValidInput nums)
      (b : Slice Std.I64) (hb : ValidInput b)
      (hlen : b.val.length ≤ nums.val.length)
      (hprefix : ∀ i (h : i < b.val.length), (b.val[i]).val = (nums.val[i]).val) :
      ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
        Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
          qb.val ≤ q.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums)
        (b : Slice Std.I64) (hb : ValidInput b)
        (hlen : b.val.length ≤ nums.val.length)
        (hprefix : ∀ i (h : i < b.val.length), (b.val[i]).val = (nums.val[i]).val), ∀ q qb, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok q →
          Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices b = ok qb →
            qb.val ≤ q.val) := by
    sorry

  /-- For every such pair (i,j) with 0 <= i, i+2 <= j < len(nums) and all consecutive differences on nums[i..j] equal, whenever the function returns a result r, r >= (j-i)*(j-i-1)/2.
    Preconditions: 1 <= len(nums) <= 5000, for every i with 0 <= i < len(nums), -1000 <= nums[i] <= 1000, and there exist integers i,j with 0 <= i, i+2 <= j < len(nums) such that nums[i..j] is arithmetic. -/
  theorem spec_10 (nums : Slice Std.I64) (hpre : ValidInput nums)
      (i j : Nat) (hij : i + 2 ≤ j) (hj : j < nums.val.length)
      (harith : ∀ k (hk1 : i ≤ k) (hk2 : k < j - 1),
        (nums.val[k+1]).val - (nums.val[k]).val
          = (nums.val[k+2]).val - (nums.val[k+1]).val) :
      ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
        tri (j - i) ≤ r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (nums : Slice Std.I64) (hpre : ValidInput nums)
        (i j : Nat) (hij : i + 2 ≤ j) (hj : j < nums.val.length)
        (harith : ∀ k (hk1 : i ≤ k) (hk2 : k < j - 1),
          (nums.val[k+1]).val - (nums.val[k]).val
            = (nums.val[k+2]).val - (nums.val[k+1]).val), ∀ r, Aegis.NumberOfArithmeticSlices.number_of_arithmetic_slices nums = ok r →
          tri (j - i) ≤ r.val) := by
    sorry

  end AegisSpec.NumberOfArithmeticSlices
