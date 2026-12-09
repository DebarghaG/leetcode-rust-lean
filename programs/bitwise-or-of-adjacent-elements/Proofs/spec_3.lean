import Aegis.OrArray.Code.Funs

/-
Proof of `spec_3` (bitwise-or-of-adjacent-elements).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.OrArray.Spec

/-!
# Specification helper lemmas for `Aegis.OrArray.or_array`
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.OrArray

namespace Aegis.Spec.OrArray

/-- `Result.ok` is injective: it cancels through equality. -/
theorem ok_injective {α : Type} (a b : α) (h : Aeneas.Std.Result.ok a = Aeneas.Std.Result.ok b) :
    a = b := by
  unfold Aeneas.Std.Result.ok Aeneas.Std.Result at h
  exact Data.Coinductive.ret_inj.mp h

/-- The bitwise OR of two `I64` values lying in `[0, 100]` lies in `[0, 127]`. -/
theorem i64_or_le_127 (a b : Std.I64)
    (ha : (0:ℤ) ≤ (↑a : ℤ) ∧ (↑a : ℤ) ≤ 100)
    (hb : (0:ℤ) ≤ (↑b : ℤ) ∧ (↑b : ℤ) ≤ 100) :
    (0:ℤ) ≤ (↑(a ||| b) : ℤ) ∧ (↑(a ||| b) : ℤ) ≤ 127 := by
  have ca : (↑a : ℤ) = a.bv.toInt := rfl
  have cb : (↑b : ℤ) = b.bv.toInt := rfl
  have cab : (↑(a ||| b) : ℤ) = (a.bv ||| b.bv).toInt := rfl
  have hsa : BitVec.sle (0#64) a.bv := by
    rw [BitVec.sle_iff_toInt_le]; rw [← ca]; exact ha.1
  have hsb : BitVec.sle (0#64) b.bv := by
    rw [BitVec.sle_iff_toInt_le]; rw [← cb]; exact hb.1
  have hna : a.bv.toInt.toNat = a.bv.toNat := BitVec.toNat_toInt_of_sle hsa
  have hnb : b.bv.toInt.toNat = b.bv.toNat := BitVec.toNat_toInt_of_sle hsb
  have hta : a.bv.toNat ≤ 100 := by
    have h1 : a.bv.toInt ≤ 100 := ha.2
    have h2 : (0:ℤ) ≤ a.bv.toInt := ha.1
    have h3 : (a.bv.toInt.toNat : ℤ) = a.bv.toInt := Int.toNat_of_nonneg h2
    rw [← hna]; omega
  have htb : b.bv.toNat ≤ 100 := by
    have h1 : b.bv.toInt ≤ 100 := hb.2
    have h2 : (0:ℤ) ≤ b.bv.toInt := hb.1
    have h3 : (b.bv.toInt.toNat : ℤ) = b.bv.toInt := Int.toNat_of_nonneg h2
    rw [← hnb]; omega
  have hlt : a.bv.toNat ||| b.bv.toNat < 2 ^ 7 := by
    apply Nat.or_lt_two_pow
    · omega
    · omega
  have hval : (↑(a ||| b) : ℤ) = ((a.bv.toNat ||| b.bv.toNat : ℕ) : ℤ) := by
    rw [cab, BitVec.toInt_or]
    have hmod : ((a.bv.toNat ||| b.bv.toNat : ℕ) : ℤ).bmod (2 ^ 64)
        = ((a.bv.toNat ||| b.bv.toNat : ℕ) : ℤ) := by
      apply Int.bmod_eq_of_le
      · have h0 : (0:ℤ) ≤ ((a.bv.toNat ||| b.bv.toNat : ℕ) : ℤ) := Nat.cast_nonneg _
        have : (0:ℤ) ≤ (2:ℤ) ^ 64 / 2 := by positivity
        omega
      · have hh : ((a.bv.toNat ||| b.bv.toNat : ℕ) : ℤ) < 2 ^ 7 := by exact_mod_cast hlt
        have : (2:ℤ) ^ 7 ≤ 2 ^ 64 := by norm_num
        omega
    rw [hmod]
  rw [hval]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hle : (a.bv.toNat ||| b.bv.toNat) ≤ 127 := by omega
  exact_mod_cast hle

/-- Binding `ok` with a function continues to that function. -/
theorem ok_bind_eq {α β : Type} (x : α) (f : α → Result β) :
    (Aeneas.Std.Result.ok x) >>= f = f x := bind_tc_ok x f

/-- Every `Usize` value is strictly below `2 ^ numBits`. -/
theorem usize_lt_base (u : Usize) : u.val < 2 ^ UScalarTy.Usize.numBits := UScalar.hmax u

/-- In-bounds `index_usize` returns the element. -/
theorem index_usize_in_bounds (v : Slice I64) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok (v.val[i]) := by
  unfold Aeneas.Std.Slice.index_usize
  have hv : v[i]? = some (v.val[i]) := by
    rw [Slice.getElem?_Usize_eq, getElem?_pos]
    congr 1
    exact h
  rw [hv]

/-- In-bounds `UScalar.add` returns the sum. -/
theorem uscalar_add_ok (i j : Usize)
    (hb : UScalar.inBounds UScalarTy.Usize ((i:ℕ) + (j:ℕ))) :
    UScalar.add i j = ok (⟨(i:ℕ)+(j:ℕ), hb⟩ : Usize) := by
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hb

/-- A `push` succeeds when the resulting length is at most `U32.max`, and the
resulting vector is `v.val.concat [x]`. -/
theorem push_ok_of_le (v : alloc.vec.Vec I64) (x : I64) (h : v.val.length + 1 ≤ U32.max) :
    ∃ r : alloc.vec.Vec I64, v.push x = ok r ∧ r.val = v.val.concat x := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  simp only
  rw [dif_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl h)]
  exact ⟨_, rfl, Slice.from_val _ _⟩

/-- Every `Usize` value is at most `Usize.max`. -/
theorem le_usize_max (v : Usize) : v.val ≤ Usize.max := by
  have hv := UScalar.hmax v
  have hdef := Usize.max_def
  have hb := Usize.numBits_def
  rw [hdef, hb] at *
  omega

/-- A `push` succeeds whenever the resulting length stays below `Usize.max`, and
the resulting vector is `v.val ++ [x]`. -/
theorem push_ok_of_le_usize (v : alloc.vec.Vec I64) (x : I64)
    (h : v.val.length + 1 ≤ Usize.max) :
    ∃ r : alloc.vec.Vec I64, v.push x = ok r ∧ r.val = v.val ++ [x] := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  have hcond : (decide ((v.val).length + 1 ≤ U32.max) || decide ((v.val).length + 1 ≤ Usize.max)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    right
    exact h
  rw [dif_pos hcond]
  refine ⟨_, rfl, ?_⟩
  show ((Aeneas.Std.Slice.from (v.val.concat x) _)).val = v.val ++ [x]
  rw [Slice.from_val, List.concat_eq_append]

/-- The list of consecutive bitwise-OR values starting at index `i`, of length
`n - i`. -/
def orSeqLAux (L : List I64) (n : ℕ) (d : I64) : ℕ → ℕ → List I64
  | _, 0 => []
  | i, (k + 1) => if h : i + 1 < n then (L.getD i d ||| L.getD (i + 1) d) :: orSeqLAux L n d (i + 1) k
                  else []

/-- The list of consecutive bitwise-OR values starting at index `i`, of length
`n - i`. -/
def orSeqL (L : List I64) (n : ℕ) (d : I64) (i : ℕ) : List I64 :=
  orSeqLAux L n d i (n - i)

/-- Auxiliary length of `orSeqLAux` by strong induction on the fuel `f`,
assuming the starting index `i` is valid and `f ≤ n - i`. -/
theorem orSeqLAux_length (L : List I64) (n : ℕ) (d : I64) :
    ∀ (f i : ℕ), i < n → f ≤ n - i → (orSeqLAux L n d i f).length = min f (n - 1 - i) := by
  intro f
  induction f with
  | zero => intro i _ _; show (orSeqLAux L n d i 0).length = 0; rfl
  | succ f ih =>
    intro i hi hf
    rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
    · rw [orSeqLAux, dif_pos hi1]
      simp only [List.length_cons]
      have hrec := ih (i + 1) (by omega) (by omega)
      rw [hrec]
      omega
    · rw [orSeqLAux, dif_neg (not_lt.mpr hi1)]
      simp only [List.length_cons, List.length_nil]
      omega

/-- Cons-unfolding of `orSeqL` at a valid starting index `i < n` with `i + 1 < n`:
the head pair is `L.getD i d ||| L.getD (i+1) d`, followed by `orSeqL` at `i+1`. -/
theorem orSeqL_cons (L : List I64) (n : ℕ) (d : I64) (i : ℕ) (hi : i < n)
    (hi1 : i + 1 < n) :
    orSeqL L n d i = (L.getD i d ||| L.getD (i + 1) d) :: orSeqL L n d (i + 1) := by
  show orSeqLAux L n d i (n - i) = _
  have hpos : 1 ≤ n - i := by omega
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  have hk2 : n - (i + 1) = k := by omega
  rw [hk, orSeqLAux, dif_pos hi1, orSeqL, hk2]

/-- Length of `orSeqL`: starting at `i < n`, it has `n - 1 - i` elements. -/
theorem orSeqL_length (L : List I64) (n : ℕ) (d : I64) (i : ℕ) (hi : i < n) :
    (orSeqL L n d i).length = n - 1 - i := by
  rw [orSeqL]
  have h := orSeqLAux_length L n d (n - i) i hi (le_refl _)
  rw [h]
  omega

/-- Element of `orSeqL` at offset `k` from a valid start `i`: it is the OR of
the `i+k`-th and `(i+k+1)`-th elements. -/
theorem orSeqL_getElem (L : List I64) (n : ℕ) (d : I64) :
    ∀ (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < n - 1 - i),
      (orSeqL L n d i).getD k (d ||| d)
        = L.getD (i + k) d ||| L.getD (i + k + 1) d := by
  intro i hi k
  induction k generalizing i with
  | zero =>
    intro hk
    have hi1 : i + 1 < n := by omega
    rw [orSeqL_cons L n d i hi hi1]
    simp only [List.getD_cons_zero]
    rfl
  | succ k ih =>
    intro hk
    have hi1 : i + 1 < n := by omega
    rw [orSeqL_cons L n d i hi hi1]
    rw [List.getD_cons_succ]
    have hrec := ih (i + 1) hi1 (by omega)
    rw [hrec]
    congr 2 <;> omega

/-- Unfold one iteration of the loop. -/
theorem or_array_loop_eq (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64)
    (i : Usize) :
    or_array_loop nums n out i =
      loop (fun p => or_array_loop.body nums n p.1 p.2) (out, i) := rfl

/-- One in-bounds iteration of the loop body. -/
theorem body_step (nums : Slice I64) (n : Usize) (out : alloc.vec.Vec I64) (i : Usize)
    (hbi : UScalar.inBounds UScalarTy.Usize (i.val + (1#usize).val))
    (hb2 : i.val < nums.val.length)
    (hb3 : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val < nums.val.length)
    (hlt : (⟨i.val + (1#usize).val, hbi⟩ : Usize) < n)
    (r : alloc.vec.Vec I64)
    (hr : out.push (nums.val[i] ||| nums.val[(⟨i.val + (1#usize).val, hbi⟩ : Usize)]) = ok r) :
    or_array_loop.body nums n out i =
      ok (cont (r, (⟨i.val + (1#usize).val, hbi⟩ : Usize))) := by
  have body_eq : or_array_loop.body nums n out i =
      (i + 1#usize) >>= fun i1 => if i1 < n then (do
        let i2 ← Slice.index_usize nums i
        let i3 ← Slice.index_usize nums i1
        let i4 ← lift (i2 ||| i3)
        let out1 ← alloc.vec.Vec.push out i4
        ok (cont (out1, i1))
      ) else ok (done out) := rfl
  rw [body_eq, show (i + 1#usize) = UScalar.add i (1#usize) from rfl,
    uscalar_add_ok i (1#usize) hbi, ok_bind_eq, if_pos hlt,
    index_usize_in_bounds nums i hb2, index_usize_in_bounds nums _ hb3]
  show (ok (nums.val[i]) >>= fun i2 =>
        ok (nums.val[(⟨i.val + (1#usize).val, hbi⟩ : Usize)]) >>= fun i3 =>
          ok (i2 ||| i3) >>= fun i4 =>
            out.push i4 >>= fun out1 =>
              ok (cont (out1, (⟨i.val + (1#usize).val, hbi⟩ : Usize))))
      = ok (cont (r, (⟨i.val + (1#usize).val, hbi⟩ : Usize)))
  rw [bind_tc_ok, bind_tc_ok, bind_tc_ok, hr, bind_tc_ok]

/-- Characterization of the loop over a natural-number index `k`, proved by
strong induction on the remaining budget `n - k`. -/
theorem or_array_loop_char_aux (nums : Slice I64) (n : Usize) (hnlen : n.val = nums.val.length) :
    ∀ (m : ℕ) (i : Usize), i.val < n.val → n.val - 1 - i.val = m →
      ∀ (out : alloc.vec.Vec I64), out.val.length + (n.val - 1 - i.val) ≤ Usize.max →
      ∃ r : alloc.vec.Vec I64, or_array_loop nums n out i = ok r ∧
        r.val = out.val ++ orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) i.val ∧
        r.val.length = out.val.length + (n.val - 1 - i.val) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hnk hmeq out hbound
    by_cases hdone : i.val + 1 = n.val
    · -- Done branch: body returns `done out`, `orSeqL` is empty.
      refine ⟨out, ?_, ?_, ?_⟩
      · -- loop body returns ok (done out)
        have hbody : or_array_loop.body nums n out i = ok (done out) := by
          have body_eq : or_array_loop.body nums n out i =
              (i + 1#usize) >>= fun i1 => if i1 < n then (do
                let i2 ← Slice.index_usize nums i
                let i3 ← Slice.index_usize nums i1
                let i4 ← lift (i2 ||| i3)
                let out1 ← alloc.vec.Vec.push out i4
                ok (cont (out1, i1))
              ) else ok (done out) := rfl
          rw [body_eq]
          have hbnd : UScalar.inBounds UScalarTy.Usize (i.val + (1#usize).val) := by
            unfold Aeneas.Std.UScalar.inBounds
            have h1 : (1#usize).val = 1 := rfl
            have hn := usize_lt_base n
            omega
          rw [show (i + 1#usize) = UScalar.add i (1#usize) from rfl,
            uscalar_add_ok i (1#usize) hbnd,
            ok_bind_eq]
          have hlt : ¬ ((⟨i.val + (1#usize).val, hbnd⟩ : Usize) < n) := by
            intro hlt'
            rw [UScalar.lt_equiv] at hlt'
            have hv1 : (1#usize).val = 1 := rfl
            have hidxv : (⟨i.val + (1#usize).val, hbnd⟩ : Usize).val = i.val + 1 := rfl
            have hd : n.val = i.val + 1 := by omega
            omega
          rw [if_neg hlt]
        rw [or_array_loop_eq, loop.eq_1, hbody]
        exact ok_bind_eq _ _
      · -- orSeqL at `i` with budget `n - 1 - i = 0` is empty
        have hzero : n.val - 1 - i.val = 0 := by omega
        show out.val = out.val ++ orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) i.val
        have hempty : orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) i.val = [] := by
          apply List.length_eq_zero_iff.mp
          rw [orSeqL_length nums.val n.val _ i.val hnk]
          omega
        rw [hempty, List.append_nil]
      · have hzero : n.val - 1 - i.val = 0 := by omega
        simp [hzero]
    · -- More iterations: use body_step then ih at index `i+1`.
      have hsucc : i.val + 1 < n.val := by omega
      -- bounds facts
      have hbi : UScalar.inBounds UScalarTy.Usize (i.val + (1#usize).val) := by
        unfold Aeneas.Std.UScalar.inBounds
        have h1 : (1#usize).val = 1 := rfl
        have hn := usize_lt_base n
        omega
      have hb2 : i.val < nums.val.length := by omega
      have hb3 : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val < nums.val.length := by
        have h1 : (1#usize).val = 1 := rfl
        show i.val + (1#usize).val < nums.val.length
        omega
      have hlt : (⟨i.val + (1#usize).val, hbi⟩ : Usize) < n := by
        rw [UScalar.lt_equiv]
        show i.val + (1#usize).val < n.val
        have hv1 : (1#usize).val = 1 := rfl
        omega
      -- One iteration: body returns cont (r, i+1).
      obtain ⟨r, hr, hrval⟩ :
          ∃ r : alloc.vec.Vec I64,
            out.push (nums.val[i] ||| nums.val[(⟨i.val + (1#usize).val, hbi⟩ : Usize)]) = ok r ∧
              r.val = out.val ++ [nums.val[i] ||| nums.val[(⟨i.val + (1#usize).val, hbi⟩ : Usize)]] := by
        have hpushle : out.val.length + 1 ≤ Usize.max := by
          have hge : 1 ≤ n.val - 1 - i.val := by omega
          omega
        exact push_ok_of_le_usize out _ hpushle
      have hbody : or_array_loop.body nums n out i =
          ok (cont (r, (⟨i.val + (1#usize).val, hbi⟩ : Usize))) :=
        body_step nums n out i hbi hb2 hb3 hlt r hr
      -- Apply the induction hypothesis at index `i + 1`.
      have hlt' : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val < n.val := by
        have h1 : (1#usize).val = 1 := rfl
        omega
      have hidx : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val = i.val + 1 := rfl
      obtain ⟨r', hr'eq, hr'val, hr'len⟩ :=
        ih (n.val - 1 - (i.val + 1)) (by omega) (⟨i.val + (1#usize).val, hbi⟩ : Usize)
          (by omega) (by omega) r
          (by
            have h1 : (1#usize).val = 1 := rfl
            have hrlen : r.val.length = out.val.length + 1 := by rw [hrval]; simp
            have hidxv : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val = i.val + 1 := rfl
            omega)
      -- Rewrite the loop via `loop.eq_1` on the body, then step into the next iteration.
      have hloop : or_array_loop nums n out i =
          or_array_loop nums n r (⟨i.val + (1#usize).val, hbi⟩ : Usize) := by
        rw [or_array_loop_eq, loop.eq_1, hbody]
        exact ok_bind_eq _ _
      refine ⟨r', ?_, ?_, ?_⟩
      · -- loop equation
        rw [hloop, hr'eq]
      · -- r'.val = r.val ++ orSeqL(i+1) = out.val ++ [pair_i] ++ orSeqL(i+1)
        rw [hr'val, hrval]
        rw [List.append_assoc]
        congr 1
        -- [pair_i] ++ orSeqL(i+1) = orSeqL(i)
        show [nums.val[i] ||| nums.val[(⟨i.val + (1#usize).val, hbi⟩ : Usize)]] ++
              orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) (i.val + 1)
            = orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) i.val
        rw [orSeqL_cons nums.val n.val _ i.val hnk (by omega)]
        simp only [List.cons_append, List.singleton_append]
        congr 1
        -- head pairs match
        congr 1
        · exact List.getElem_eq_getD _
        · exact List.getElem_eq_getD _
      · -- length
        have hlen1 : r.val.length = out.val.length + 1 := by
          rw [hrval]; simp
        have hidx1 : (⟨i.val + (1#usize).val, hbi⟩ : Usize).val = i.val + 1 := rfl
        have hlen2 : r'.length = r.val.length + (orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) (⟨i.val + (1#usize).val, hbi⟩ : Usize).val).length := by
          simp [hr'val]
        have hlen3 : (orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) (⟨i.val + (1#usize).val, hbi⟩ : Usize).val).length = n.val - 1 - (i.val + 1) := by
          rw [hidx1]
          exact orSeqL_length nums.val n.val _ (i.val + 1) (by omega)
        omega

/-- Characterization of the loop: starting from `out` at index `i`, the loop
produces a vector whose list is `out` appended with the OR-chain `orSeqL`, with
length increased by `n - i`. -/
theorem or_array_loop_char (nums : Slice I64) (n : Usize) (hnlen : n.val = nums.val.length)
    (out : alloc.vec.Vec I64) (i : Usize) (hin : i.val < n.val)
    (hbound : out.val.length + (n.val - 1 - i.val) ≤ Usize.max) :
    ∃ r : alloc.vec.Vec I64, or_array_loop nums n out i = ok r ∧
      r.val = out.val ++ orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) i.val ∧
      r.val.length = out.val.length + (n.val - 1 - i.val) := by
  exact or_array_loop_char_aux nums n hnlen (n.val - 1 - i.val) i hin rfl out hbound


end Aegis.Spec.OrArray

end -- Aegis.OrArray.Spec

/-!
# Specifications of `Aegis.OrArray.or_array`

LeetCode problem `bitwise-or-of-adjacent-elements`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result
open Aegis.OrArray

namespace AegisSpec.OrArray

/-- The function returns a result r and len(r) = len(nums) - 1; moreover, for every i with 0 <= i < len(nums) - 1, r[i] = nums[i] | nums[i+1], where | is bitwise OR on 64-bit integers.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ (r : alloc.vec.Vec I64) (_hok : or_array nums = ok r)
      (hlen : r.val.length = nums.val.length - 1),
      ∀ (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val = (nums.val[i] ||| nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, len(r) = len(nums) - 1.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1 := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      r.val.length = nums.val.length - 1) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, 0 <= r[i] <= 127.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127 := by
  intro r hok _hlen j hj
  -- Set n = len(nums) and unfold `or_array`.
  set n : Usize := Slice.len nums with hn_def
  have hnlen : n.val = nums.val.length := rfl
  have hn2 : (2 : ℕ) ≤ nums.val.length := hmin
  -- The `if` guard is false since n ≥ 2.
  have hguard : ¬ (n < 2#usize) := by
    intro hc
    rw [UScalar.lt_equiv] at hc
    have hv1 : (2#usize).val = 2 := rfl
    rw [hnlen] at hc
    omega
  -- Unfold `or_array`.
  have hor : or_array nums = or_array_loop nums n (alloc.vec.Vec.new I64) (0#usize) := by
    show (if n < 2#usize then ok (alloc.vec.Vec.new I64)
        else or_array_loop nums n (alloc.vec.Vec.new I64) 0#usize) = _
    rw [if_neg hguard]
  rw [hor] at hok
  -- Apply the loop characterization.
  have h0 : (0#usize).val = 0 := rfl
  have hin : (0#usize).val < n.val := by
    rw [h0, hnlen]; omega
  have hnewlen : (alloc.vec.Vec.new I64).val.length = 0 := by
    show ([].length) = 0; rfl
  have hbound : (alloc.vec.Vec.new I64).val.length + (n.val - 1 - (0#usize).val) ≤ Usize.max := by
    rw [hnewlen]
    have := Aegis.Spec.OrArray.le_usize_max n
    omega
  obtain ⟨r', hr'eq, hr'val, hr'len⟩ :=
    Aegis.Spec.OrArray.or_array_loop_char nums n hnlen (alloc.vec.Vec.new I64) (0#usize) hin hbound
  rw [hr'eq] at hok
  -- hok : ok r' = ok r, so r = r'.
  have hrr : r = r' := (Aegis.Spec.OrArray.ok_injective r' r hok).symm
  subst hrr
  -- r'.val = orSeqL from index 0 (the new vector is empty).
  have hnewval : (alloc.vec.Vec.new I64).val = [] := rfl
  have hrlist : r.val = Aegis.Spec.OrArray.orSeqL nums.val n.val (⟨0, by norm_num⟩ : I64) (0#usize).val := by
    rw [hr'val, hnewval, List.nil_append]
  -- Bounds on j.
  have hjn : j < n.val := by rw [hnlen]; omega
  have hzero : (0#usize).val = 0 := rfl
  have hjlen : j < n.val - 1 - (0#usize).val := by
    rw [hzero]; omega
  -- Express `r.val[j]` via `getD` and the OR-chain formula.
  have hget : r.val[j] =
      nums.val.getD (0 + j) (⟨0, by norm_num⟩ : I64)
        ||| nums.val.getD (0 + j + 1) (⟨0, by norm_num⟩ : I64) := by
    rw [List.getElem_eq_getD, hrlist]
    exact Aegis.Spec.OrArray.orSeqL_getElem nums.val n.val _ (0#usize).val hin j hjlen
  -- Bounds on the two operands.
  have hj1 : j < nums.val.length := by omega
  have hj2 : j + 1 < nums.val.length := by omega
  have hb1 := hrange j hj1
  have hb2 := hrange (j + 1) hj2
  -- Convert `getD` back to `getElem`.
  have hg1 : nums.val.getD (0 + j) (⟨0, by norm_num⟩ : I64) = nums.val[j] := by
    rw [zero_add, List.getElem_eq_getD]
  have hg2 : nums.val.getD (0 + j + 1) (⟨0, by norm_num⟩ : I64) = nums.val[j + 1] := by
    rw [zero_add, List.getElem_eq_getD]
  rw [hget, hg1, hg2]
  exact Aegis.Spec.OrArray.i64_or_le_127 (nums.val[j]) (nums.val[j + 1]) hb1 hb2

theorem spec_3_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        0 ≤ (r.val[i]).val ∧ (r.val[i]).val ≤ 127) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] >= nums[i] and r[i] >= nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val ≤ (r.val[i]).val ∧ (nums.val[i + 1]).val ≤ (r.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, r[i] <= nums[i] + nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (r.val[i]).val ≤ (nums.val[i]).val + (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = 0 then r[i] = nums[i+1].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = 0 → (r.val[i]).val = (nums.val[i + 1]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i+1] = 0 then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i + 1]).val = 0 → (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Whenever the function returns a result r on an input satisfying the precondition, for every i with 0 <= i < len(nums) - 1, if nums[i] = nums[i+1] then r[i] = nums[i].
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∀ (r : alloc.vec.Vec I64), or_array nums = ok r →
      ∀ (_hlen : r.val.length = nums.val.length - 1)
        (i : Nat) (hi : i < nums.val.length - 1),
        (nums.val[i]).val = (nums.val[i + 1]).val →
          (r.val[i]).val = (nums.val[i]).val) := by
  sorry

/-- Let n = len(a) = len(b), and let i be any index with 0 <= i < n - 1. If a[i] = b[i] and a[i+1] = b[i+1], then whenever or_array(a) returns r_a and or_array(b) returns r_b, r_a[i] = r_b[i].
  Preconditions: For two slices a and b, both satisfy 2 <= len(a) = len(b) <= 100, and every entry of a and every entry of b lies in [0, 100]. -/
theorem spec_9 (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100) :
    ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (a b : Slice I64)
    (hmin : 2 ≤ a.val.length)
    (hlen : a.val.length = b.val.length)
    (hmax : a.val.length ≤ 100)
    (hrange_a : ∀ (i : Nat) (hi : i < a.val.length),
      0 ≤ (a.val[i]).val ∧ (a.val[i]).val ≤ 100)
    (hrange_b : ∀ (i : Nat) (hi : i < b.val.length),
      0 ≤ (b.val[i]).val ∧ (b.val[i]).val ≤ 100), ∀ (i : Nat) (hi : i < a.val.length - 1),
      (a.val[i]).val = (b.val[i]).val →
      (a.val[i + 1]).val = (b.val[i + 1]).val →
      ∀ (ra rb : alloc.vec.Vec I64),
        or_array a = ok ra → or_array b = ok rb →
        (_hlen_a : ra.val.length = a.val.length - 1) →
        (_hlen_b : rb.val.length = b.val.length - 1) →
        (ra.val[i]).val = (rb.val[i]).val) := by
  sorry

/-- The function returns a result r (it does not fail) for every slice nums satisfying the precondition.
  Preconditions: 2 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 0 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100) :
    ∃ r : alloc.vec.Vec I64, or_array nums = ok r := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice I64)
    (hmin : 2 ≤ nums.val.length)
    (hmax : nums.val.length ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < nums.val.length),
      0 ≤ (nums.val[i]).val ∧ (nums.val[i]).val ≤ 100), ∃ r : alloc.vec.Vec I64, or_array nums = ok r) := by
  sorry

end AegisSpec.OrArray
