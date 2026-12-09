import Aegis.CheckStraightLine.Code.Funs

/-
Proof of `spec_2` (check-if-it-is-a-straight-line).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.CheckStraightLine.Code.Dev

/-!
# Support lemmas for `check_straight_line`

These prove that the well-founded loop in `check_straight_line` returns `ok`
under the preconditions, i.e. the function is total.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.CheckStraightLine

def pts' (coordinates : Slice (alloc.vec.Vec Std.I64)) : List (List ℤ) :=
  coordinates.val.map (fun v => v.val.map (fun z => z.val))

def px' (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
  ((pts' coordinates).getD i []).getD 0 0

def py' (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
  ((pts' coordinates).getD i []).getD 1 0

/-- The number of bits in the `Usize` scalar type is at least `32`. -/
theorem numBits_ge : (32 : ℕ) ≤ System.Platform.numBits := by
  unfold System.Platform.numBits
  obtain ⟨v, hv⟩ := System.Platform.getNumBits ()
  rcases hv with hv | hv <;> simp only [hv] <;> norm_num

/-- In-bounds access via `Slice.index_usize` returns `ok`. -/
theorem index_usize_ok {α : Type} (s : Slice α) (i : Usize) (h : (i:ℕ) < s.len) :
    s.index_usize i = ok (s.val[i]) := by
  unfold Slice.index_usize
  have : (s.val : List α)[(i:ℕ)]? = some (s.val[(i:ℕ)]) :=
    List.getElem?_eq_getElem h
  rw [show s[i]? = (s.val : List α)[(i:ℕ)]? from rfl, this]
  rfl

/-- In-bounds access via `Vec.index` with the `Usize` slice index returns `ok`. -/
theorem vec_index_ok {T : Type} (v : alloc.vec.Vec T) (j : Usize) (h : (j:ℕ) < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v j = ok (v[j]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show v.slice.index_usize j = ok v[j]
  have hlen : (j:ℕ) < v.slice.len := h
  unfold Slice.index_usize
  have : (v.slice.val : List T)[(j:ℕ)]? = some (v.slice.val[(j:ℕ)]) :=
    List.getElem?_eq_getElem hlen
  rw [show v.slice[j]? = (v.slice.val : List T)[(j:ℕ)]? from rfl, this]
  rfl

/-- Every `I64` value lies in the valid range, so `check_bounds I64 x = true`. -/
theorem check_bounds_I64 (x : Std.I64) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((x : ℤ)) = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  have hlt : ((x : ℤ)) < 2 ^ (64 - 1) := by
    have := BitVec.toInt_lt (x := x.bv)
    simpa using this
  have hge : -2 ^ (64 - 1) ≤ ((x : ℤ)) := by
    have := BitVec.le_toInt (x := x.bv)
    simpa using this
  show decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ (x : ℤ) ∧
      (x : ℤ) < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true
  have : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [this, decide_eq_true_eq]
  exact ⟨hge, hlt⟩

/-- The valid range for `I64`. -/
theorem I64_range (x : Std.I64) : -2 ^ (63) ≤ (x : ℤ) ∧ (x : ℤ) < 2 ^ (63) := by
  constructor
  · have := BitVec.le_toInt (x := x.bv)
    simpa using this
  · have := BitVec.toInt_lt (x := x.bv)
    simpa using this

/-- `check_bounds I64 z = true` for any integer `z` in range. -/
theorem check_bounds_I64_of_range (z : ℤ) (h : -2 ^ 63 ≤ z ∧ z < 2 ^ 63) :
    Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 z = true := by
  unfold Aeneas.Std.IScalar.check_bounds
  show decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ z ∧
      z < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true
  have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  rw [hb, decide_eq_true_eq]
  simpa using h

/-- Product bound: if `|a|, |b| ≤ 20000` then `|a*b| ≤ 400000000`. -/
theorem prod_bound (a b : ℤ) (ha1 : -20000 ≤ a) (ha2 : a ≤ 20000)
    (hb1 : -20000 ≤ b) (hb2 : b ≤ 20000) :
    -(400000000 : ℤ) ≤ a * b ∧ a * b ≤ 400000000 := by
  constructor <;> nlinarith [mul_le_mul (abs_le.mpr ⟨ha1, ha2⟩) (abs_le.mpr ⟨hb1, hb2⟩)
    (abs_nonneg _) (by norm_num : (0:ℤ) ≤ 20000), abs_le.mpr ⟨ha1, ha2⟩,
    abs_le.mpr ⟨hb1, hb2⟩]

/-- The integer value stored by `ofIntCore` is recovered by the coercion. -/
theorem ofIntCore_coe (w : ℤ)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ w ∧ w < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) w h) : ℤ) = w := by
  have hb : Aeneas.Std.IScalarTy.I64.numBits = 64 := rfl
  have hr : (-2 ^ 63 : ℤ) ≤ w := by have := h.1; rwa [hb] at this
  have hu : w < (2 ^ 63 : ℤ) := by have := h.2; rwa [hb] at this
  have hbmod : w.bmod ((2 ^ 64 : Nat)) = w := by
    apply Int.bmod_eq_of_le
    · have : ((2 ^ 64 : Nat) : ℤ) / 2 = 2 ^ 63 := by norm_num
      omega
    · have : ((2 ^ 64 : Nat) : ℤ) + 1 = 2 ^ 64 + 1 := by norm_num
      have h2 : (((2 ^ 64 : Nat) : ℤ) + 1) / 2 = 2 ^ 63 := by norm_num
      omega
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  simp only [BitVec.ofFin_eq_ofNat]
  rw [hb]
  have heq : BitVec.ofNat 64 ((w % 2 ^ 64).toNat) = BitVec.ofInt 64 w := by
    rw [BitVec.ofInt, BitVec.ofNatLT_eq_ofNat]; norm_num
  rw [heq, BitVec.toInt_ofInt, hbmod]

/-- The coercion of `ofIntCore w` lies in any symmetric range containing `w`. -/
theorem ofIntCore_abs_le (w : ℤ) (M : ℤ)
    (hM : -M ≤ w ∧ w ≤ M)
    (h : -2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ w ∧ w < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) :
    -(M) ≤ ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) w h) : ℤ) ∧
      ((Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) w h) : ℤ) ≤ M := by
  rw [ofIntCore_coe w h]; exact hM

/-- Subtraction on `Result I64` returns `ok` when the operands are bounded. -/
theorem sub_ok (a b : Std.I64) (M : ℤ) (ha1 : -M ≤ a) (ha2 : (a : ℤ) ≤ M)
    (hb1 : -M ≤ b) (hb2 : (b : ℤ) ≤ M) (hM : 2 * M < 2 ^ 63) :
    @HSub.hSub Std.I64 Std.I64 (Result Std.I64) Aeneas.Std.instHSubIScalarResult a b
      = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
          ((a : ℤ) - (b : ℤ)) (by
            refine ⟨?_, ?_⟩ <;>
              · simp only [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]; omega)) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hc : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((a : ℤ) - (b : ℤ)) = true := by
    apply check_bounds_I64_of_range
    exact ⟨by omega, by omega⟩
  simp only [hc, dif_pos]

/-- Multiplication on `Result I64` returns `ok` when the operands are bounded. -/
theorem mul_ok (a b : Std.I64) (M : ℤ) (ha1 : -M ≤ a) (ha2 : (a : ℤ) ≤ M)
    (hb1 : -M ≤ b) (hb2 : (b : ℤ) ≤ M) (hM : M * M < 2 ^ 63) :
    @HMul.hMul Std.I64 Std.I64 (Result Std.I64) Aeneas.Std.instHMulIScalarResult a b
      = ok (Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64)
          ((a : ℤ) * (b : ℤ)) (by
            have habs : |((a : ℤ) * (b : ℤ))| ≤ M * M := by
              rw [abs_mul]
              have hA : |(a : ℤ)| ≤ M := abs_le.mpr ⟨ha1, ha2⟩
              have hB : |(b : ℤ)| ≤ M := abs_le.mpr ⟨hb1, hb2⟩
              exact mul_le_mul hA hB (abs_nonneg _) (by linarith)
            have h1 : -(M * M) ≤ (a : ℤ) * (b : ℤ) := by
              have := abs_le.mp habs; linarith [this.1]
            have h2 : (a : ℤ) * (b : ℤ) ≤ M * M := by
              have := abs_le.mp habs; linarith [this.2]
            simp only [show Aeneas.Std.IScalarTy.I64.numBits = 64 from rfl]
            norm_num
            constructor <;> linarith)) := by
  show Aeneas.Std.IScalar.mul a b = _
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hc : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 ((a : ℤ) * (b : ℤ)) = true := by
    apply check_bounds_I64_of_range
    have habs : |((a : ℤ) * (b : ℤ))| ≤ M * M := by
      rw [abs_mul]
      have hA : |(a : ℤ)| ≤ M := abs_le.mpr ⟨ha1, ha2⟩
      have hB : |(b : ℤ)| ≤ M := abs_le.mpr ⟨hb1, hb2⟩
      exact mul_le_mul hA hB (abs_nonneg _) (by linarith)
    have h1 : -(M * M) ≤ (a : ℤ) * (b : ℤ) := (abs_le.mp habs).1
    have h2 : (a : ℤ) * (b : ℤ) ≤ M * M := (abs_le.mp habs).2
    refine ⟨by linarith, by linarith⟩
  simp only [hc, dif_pos]

/-- Addition on `Result Usize` returns `ok` when the sum is below `2^32`. -/
theorem add_ok (x y : Std.Usize) (h : ((x : ℕ) + (y : ℕ) : ℤ) < 2 ^ 32) :
    @HAdd.hAdd Std.Usize Std.Usize (Result Std.Usize) Aeneas.Std.instHAddUScalarResult x y
      = ok (Aeneas.Std.UScalar.ofNatCore ((x : ℕ) + (y : ℕ))
          (by
            have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
            have : ((x : ℕ) + (y : ℕ)) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
              calc ((x : ℕ) + (y : ℕ)) < 2 ^ 32 := by exact_mod_cast h
                _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
                    exact Nat.pow_le_pow_right (by norm_num) hlb
            exact this)) := by
  show Aeneas.Std.UScalar.add x y = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.Result.ofOption
  have hc : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize ((x : ℕ) + (y : ℕ)) = true := by
    unfold Aeneas.Std.UScalar.check_bounds
    rw [decide_eq_true_eq]
    have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
    calc ((x : ℕ) + (y : ℕ)) < 2 ^ 32 := by exact_mod_cast h
      _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb
  simp only [hc, dif_pos]

/-- The `i`-th element of `pts'` equals the list of integer coordinates of the
    `i`-th point. -/
theorem pts'_getD (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
    (hi : i < coordinates.val.length) :
    (pts' coordinates).getD i [] = (coordinates.val[i]).val.map (fun z => z.val) := by
  unfold pts'
  have hi' : (i : ℕ) < (List.map (fun v => v.val.map (fun z => z.val)) coordinates.val).length := by
    simpa using hi
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map]


/-- Relation between `px'` and the indexed `I64` value at position `0`. -/
theorem px'_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
    (hi : i < coordinates.val.length)
    (h0 : 0 < (coordinates.val[i]).length) :
    px' coordinates i = ((coordinates.val[i][0]'h0 : Std.I64) : ℤ) := by
  unfold px'
  rw [pts'_getD coordinates i hi]
  have h0' : 0 < ((coordinates.val[i]).val.map (fun z => z.val)).length := by
    simpa using h0
  rw [List.getD_eq_getElem _ _ h0', List.getElem_map]
  rfl

/-- Relation between `py'` and the indexed `I64` value at position `1`. -/
theorem py'_eq (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ)
    (hi : i < coordinates.val.length)
    (h0 : 1 < (coordinates.val[i]).length) :
    py' coordinates i = ((coordinates.val[i][1]'h0 : Std.I64) : ℤ) := by
  unfold py'
  rw [pts'_getD coordinates i hi]
  have h0' : 1 < ((coordinates.val[i]).val.map (fun z => z.val)).length := by
    simpa using h0
  rw [List.getD_eq_getElem _ _ h0', List.getElem_map]
  rfl

/-- The loop body always returns `ok` (some control-flow value), under the bounds. -/
theorem body_always_ok (coordinates : Slice (alloc.vec.Vec Std.I64)) (n : Std.Usize)
    (x0 y0 dx dy : Std.I64) (i : Std.Usize)
    (hi : (i : ℕ) < coordinates.len)
    (hx0 : (-10000 : ℤ) ≤ (x0 : ℤ) ∧ (x0 : ℤ) ≤ 10000) (hy0 : (-10000 : ℤ) ≤ (y0 : ℤ) ∧ (y0 : ℤ) ≤ 10000)
    (hdx : (-20000 : ℤ) ≤ (dx : ℤ) ∧ (dx : ℤ) ≤ 20000) (hdy : (-20000 : ℤ) ≤ (dy : ℤ) ∧ (dy : ℤ) ≤ 20000)
    (hxi : (-10000 : ℤ) ≤ px' coordinates i ∧ px' coordinates i ≤ 10000)
    (hyi : (-10000 : ℤ) ≤ py' coordinates i ∧ py' coordinates i ≤ 10000)
    (hdims : ((pts' coordinates).getD i []).length = 2)
    (hi32 : ((i : ℕ) + 1 : ℤ) < 2 ^ 32) :
    (∃ b : Bool, check_straight_line_loop.body coordinates n x0 y0 dx dy i = ok (ControlFlow.done b)) ∨
      check_straight_line_loop.body coordinates n x0 y0 dx dy i =
        ok (ControlFlow.cont (Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1)
          (by
            have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
            have : ((i : ℕ) + 1 : ℤ) < 2 ^ 32 := hi32
            calc ((i : ℕ) + 1) < 2 ^ 32 := by exact_mod_cast this
              _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb))) := by
  -- relate px'/py' to the indexed I64 values
  have hlen2 : (coordinates.val[(i : ℕ)]).length = 2 := by
    have hi' : (i : ℕ) < (List.map (fun v => v.val.map (fun z => z.val)) coordinates.val).length := by
      simpa using hi
    have heq : (pts' coordinates).getD (i : ℕ) [] = (coordinates.val[(i : ℕ)]).val.map (fun z => z.val) := by
      unfold pts'
      rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
      rfl
    rw [heq] at hdims
    simpa [List.length_map] using hdims
  have h0 : 0 < (coordinates.val[(i : ℕ)]).length := by omega
  have h1 : 1 < (coordinates.val[(i : ℕ)]).length := by omega
  unfold check_straight_line_loop.body
  -- bounds on the indexed I64 values coming from px'/py'
  have hxib : (-10000 : ℤ) ≤ ((coordinates.val[(i : ℕ)][0]'h0 : Std.I64) : ℤ) ∧
      ((coordinates.val[(i : ℕ)][0]'h0 : Std.I64) : ℤ) ≤ 10000 := by
    rw [← px'_eq coordinates i hi h0]; exact hxi
  have hyib : (-10000 : ℤ) ≤ ((coordinates.val[(i : ℕ)][1]'h1 : Std.I64) : ℤ) ∧
      ((coordinates.val[(i : ℕ)][1]'h1 : Std.I64) : ℤ) ≤ 10000 := by
    rw [← py'_eq coordinates i hi h1]; exact hyi
  by_cases hin : i < n
  · -- in-bounds: reduce the body
    rw [if_pos hin]
    have hiz : Slice.index_usize coordinates i = ok (coordinates.val[(i : ℕ)]) :=
      index_usize_ok coordinates i hi
    have hxz : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (coordinates.val[(i : ℕ)]) 0#usize
        = ok ((coordinates.val[(i : ℕ)][0]'h0 : Std.I64)) :=
      vec_index_ok (coordinates.val[(i : ℕ)]) 0#usize (by simpa using h0)
    have hyz : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        (coordinates.val[(i : ℕ)]) 1#usize
        = ok ((coordinates.val[(i : ℕ)][1]'h1 : Std.I64)) :=
      vec_index_ok (coordinates.val[(i : ℕ)]) 1#usize (by simpa using h1)
    simp only [hiz, hxz, hyz, bind_ok]
    -- now the arithmetic on I64
    rw [sub_ok _ x0 10000 hxib.1 hxib.2 hx0.1 hx0.2 (by norm_num)]
    simp only [bind_ok]
    rw [mul_ok _ dy 20000 (by simp only [ofIntCore_coe]; linarith [hxib.1, hx0.1])
        (by simp only [ofIntCore_coe]; linarith [hxib.2, hx0.2]) hdy.1 hdy.2 (by norm_num)]
    simp only [bind_ok]
    rw [sub_ok _ y0 10000 hyib.1 hyib.2 hy0.1 hy0.2 (by norm_num)]
    simp only [bind_ok]
    rw [mul_ok _ dx 20000 (by simp only [ofIntCore_coe]; linarith [hyib.1, hy0.1])
        (by simp only [ofIntCore_coe]; linarith [hyib.2, hy0.2]) hdx.1 hdx.2 (by norm_num)]
    simp only [bind_ok]
    -- the cross product difference
    rw [sub_ok _ _ 800000000
        (by simp only [ofIntCore_coe]
            have := prod_bound (((coordinates.val[(i : ℕ)][0]'h0 : Std.I64) : ℤ) - ((x0 : ℤ)))
              ((dy : ℤ)) (by linarith [hxib.1, hx0.2]) (by linarith [hxib.2, hx0.1])
              (by linarith [hdy.1]) (by linarith [hdy.2])
            linarith [this.1, this.2])
        (by simp only [ofIntCore_coe]
            have := prod_bound (((coordinates.val[(i : ℕ)][0]'h0 : Std.I64) : ℤ) - ((x0 : ℤ)))
              ((dy : ℤ)) (by linarith [hxib.1, hx0.2]) (by linarith [hxib.2, hx0.1])
              (by linarith [hdy.1]) (by linarith [hdy.2])
            linarith [this.1, this.2])
        (by simp only [ofIntCore_coe]
            have := prod_bound (((coordinates.val[(i : ℕ)][1]'h1 : Std.I64) : ℤ) - ((y0 : ℤ)))
              ((dx : ℤ)) (by linarith [hyib.1, hy0.2]) (by linarith [hyib.2, hy0.1])
              (by linarith [hdx.1]) (by linarith [hdx.2])
            linarith [this.1, this.2])
        (by simp only [ofIntCore_coe]
            have := prod_bound (((coordinates.val[(i : ℕ)][1]'h1 : Std.I64) : ℤ) - ((y0 : ℤ)))
              ((dx : ℤ)) (by linarith [hyib.1, hy0.2]) (by linarith [hyib.2, hy0.1])
              (by linarith [hdx.1]) (by linarith [hdx.2])
            linarith [this.1, this.2])
        (by norm_num)]
    simp only [bind_ok]
    split_ifs with hcross
    · exact Or.inl ⟨false, rfl⟩
    · refine Or.inr ?_
      have hadd : (i + 1#usize : Result Std.Usize)
            = ok (Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1)
                (by
                  have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
                  have : ((i : ℕ) + 1 : ℤ) < 2 ^ 32 := hi32
                  calc ((i : ℕ) + 1) < 2 ^ 32 := by exact_mod_cast this
                    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb)) := by
            simpa using add_ok i 1#usize (by
              have : ((i : ℕ) + 1 : ℤ) < 2 ^ 32 := hi32
              push_cast
              exact this)
      rw [hadd]
      exact bind_ok _ _
  · refine Or.inl ⟨true, ?_⟩
    rw [if_neg hin]

/-- The step function used by the loop's fixpoint is monotone. -/
theorem loop_step_monotone (body : Std.Usize → Result (ControlFlow Std.Usize Bool)) :
    Lean.Order.monotone
      (fun (f : Std.Usize → Result Bool) (x : Std.Usize) =>
        (do let r ← body x
            match r with
              | ControlFlow.cont x => f x
              | ControlFlow.done x => ok x)) := by
  intro f g hfg
  intro x
  exact Lean.Order.MonoBind.bind_mono_right (a := body x)
    (f₁ := fun r => match r with
      | ControlFlow.cont y => f y
      | ControlFlow.done y => ok y)
    (f₂ := fun r => match r with
      | ControlFlow.cont y => g y
      | ControlFlow.done y => ok y)
    (fun y => by
      match y with
      | ControlFlow.cont z => exact hfg z
      | ControlFlow.done z =>
          exact Lean.Order.PartialOrder.rel_refl)

/-- One unfolding step of the loop: `loop body i = do r ← body i; match r ...`. -/
theorem check_straight_line_loop_step (coordinates : Slice (alloc.vec.Vec Std.I64))
    (n : Std.Usize) (x0 y0 dx dy : Std.I64) (i : Std.Usize) :
    check_straight_line_loop coordinates n x0 y0 dx dy i =
      (do let r ← check_straight_line_loop.body coordinates n x0 y0 dx dy i
          match r with
            | ControlFlow.cont x => check_straight_line_loop coordinates n x0 y0 dx dy x
            | ControlFlow.done x => ok x) := by
  conv_lhs => rw [check_straight_line_loop]
  show Aeneas.Std.loop (fun i1 => check_straight_line_loop.body coordinates n x0 y0 dx dy i1) i = _
  unfold Aeneas.Std.loop
  simp only [check_straight_line_loop]
  congr 1
  funext r
  cases r <;> rfl

/-- The loop returns `ok r` under the preconditions, by strong induction on the
    remaining count `n - i`. -/
theorem check_straight_line_loop_returns_ok (coordinates : Slice (alloc.vec.Vec Std.I64))
    (n : Std.Usize) (x0 y0 dx dy : Std.I64)
    (hxb : (-10000 : ℤ) ≤ (x0 : ℤ) ∧ (x0 : ℤ) ≤ 10000)
    (hyb : (-10000 : ℤ) ≤ (y0 : ℤ) ∧ (y0 : ℤ) ≤ 10000)
    (hdb : (-20000 : ℤ) ≤ (dx : ℤ) ∧ (dx : ℤ) ≤ 20000)
    (hdbb : (-20000 : ℤ) ≤ (dy : ℤ) ∧ (dy : ℤ) ≤ 20000)
    (hdims : ∀ j, j < coordinates.val.length →
      ((pts' coordinates).getD j []).length = 2)
    (hpx : ∀ j, j < coordinates.val.length →
      (-10000 : ℤ) ≤ px' coordinates j ∧ px' coordinates j ≤ 10000)
    (hpy : ∀ j, j < coordinates.val.length →
      (-10000 : ℤ) ≤ py' coordinates j ∧ py' coordinates j ≤ 10000)
    (hlen : (n : ℕ) = coordinates.val.length)
    (hlen_le : coordinates.val.length ≤ 1000) :
    ∀ m : ℕ, ∀ i : Std.Usize, (i : ℕ) + m = (n : ℕ) →
      ∃ r : Bool, check_straight_line_loop coordinates n x0 y0 dx dy i = ok r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    by_cases hin : i < n
    swap
    · -- out of bounds: body returns done true
      refine ⟨true, ?_⟩
      rw [check_straight_line_loop_step]
      have hb : check_straight_line_loop.body coordinates n x0 y0 dx dy i
          = ok (ControlFlow.done true) := by
        unfold check_straight_line_loop.body
        rw [if_neg hin]
      rw [hb]; simp only [bind_ok]
    -- i < n
    have hil : (i : ℕ) < coordinates.val.length := by rw [← hlen]; exact hin
    -- bounds at i
    have hxi := hpx i hil
    have hyi := hpy i hil
    have hdi := hdims i hil
    -- hi32 : (i+1) < 2^32, always true since i < 1000
    have hi32 : ((i : ℕ) + 1 : ℤ) < 2 ^ 32 := by
      have hi1000 : (i : ℕ) < 1000 := lt_of_lt_of_le hil hlen_le
      have : ((i : ℕ) + 1 : ℕ) < 2 ^ 32 := by
        have : (i : ℕ) ≤ 999 := by omega
        omega
      exact_mod_cast this
    -- body returns ok (done b) or ok (cont (i+1))
    have hb := body_always_ok coordinates n x0 y0 dx dy i hil hxb hyb hdb hdbb hxi hyi hdi hi32
    rw [check_straight_line_loop_step]
    rcases hb with ⟨b, hbc⟩ | hbc
    · rw [hbc]; simpa only [bind_ok] using ⟨b, rfl⟩
    · -- cont case: value is i+1
      -- the recursive call is at ofNatCore (i+1)
      have hx'val : ((Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1)
          (by
            have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
            calc ((i : ℕ) + 1) < 2 ^ 32 := by exact_mod_cast hi32
              _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb) :
            Std.Usize) : ℕ) = (i : ℕ) + 1 :=
        Aeneas.Std.UScalar.ofNatCore_val_eq _
      have hm1 : m - 1 < m := by omega
      have hmeq : ((Aeneas.Std.UScalar.ofNatCore ((i : ℕ) + 1)
          (by
            have hlb : (32 : ℕ) ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
            calc ((i : ℕ) + 1) < 2 ^ 32 := by exact_mod_cast hi32
              _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hlb) :
          Std.Usize) : ℕ) + (m - 1) = (n : ℕ) := by rw [hx'val]; omega
      obtain ⟨r, hr⟩ := ih (m - 1) hm1 _ hmeq
      refine ⟨r, ?_⟩
      rw [hbc]
      simpa only [bind_ok] using hr

end Aegis.CheckStraightLine

end -- Aegis.CheckStraightLine.Code.Dev

/-!
# Specifications of `Aegis.CheckStraightLine.check_straight_line`

LeetCode problem `check-if-it-is-a-straight-line`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.CheckStraightLine

  open Aegis.CheckStraightLine

  def pts (coordinates : Slice (alloc.vec.Vec Std.I64)) : List (List ℤ) :=
    coordinates.val.map (fun v => v.val.map (fun z => z.val))

  def px (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
    ((pts coordinates).getD i []).getD 0 0

  def py (coordinates : Slice (alloc.vec.Vec Std.I64)) (i : ℕ) : ℤ :=
    ((pts coordinates).getD i []).getD 1 0

  def D (coordinates : Slice (alloc.vec.Vec Std.I64)) (i j k : ℕ) : ℤ :=
    (px coordinates j - px coordinates i) * (py coordinates k - py coordinates i) -
      (py coordinates j - py coordinates i) * (px coordinates k - px coordinates i)

  def Dshift (coordinates : Slice (alloc.vec.Vec Std.I64)) (u v : ℤ) (i j k : ℕ) : ℤ :=
    ((px coordinates j + u) - (px coordinates i + u)) *
        ((py coordinates k + v) - (py coordinates i + v)) -
      ((py coordinates j + v) - (py coordinates i + v)) *
        ((px coordinates k + u) - (px coordinates i + u))

  def Dswap (coordinates : Slice (alloc.vec.Vec Std.I64)) (i j k : ℕ) : ℤ :=
    (py coordinates j - py coordinates i) * (px coordinates k - px coordinates i) -
      (px coordinates j - px coordinates i) * (py coordinates k - py coordinates i)

  def Collinear (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length → D coordinates i j k = 0

  def CollinearShift (coordinates : Slice (alloc.vec.Vec Std.I64)) (u v : ℤ) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length →
      Dshift coordinates u v i j k = 0

  def CollinearSwap (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop :=
    ∀ i j k : ℕ, i < j → j < k → k < coordinates.val.length →
      Dswap coordinates i j k = 0

  structure Pre (coordinates : Slice (alloc.vec.Vec Std.I64)) : Prop where

    len_ge_two : 2 ≤ coordinates.val.length

    len_le_thousand : coordinates.val.length ≤ 1000

    dims : ∀ i, i < coordinates.val.length → ((pts coordinates).getD i []).length = 2

    x_bounds : ∀ i, i < coordinates.val.length →
      -10000 ≤ px coordinates i ∧ px coordinates i ≤ 10000

    y_bounds : ∀ i, i < coordinates.val.length →
      -10000 ≤ py coordinates i ∧ py coordinates i ≤ 10000

    distinct : ∀ i j, i < j → j < coordinates.val.length →
      ¬ (px coordinates i = px coordinates j ∧ py coordinates i = py coordinates j)

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1], interpreted as mathematical integers. For 0 <= i,j,k < n define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, r = true if and only if for every i,j,k with 0 <= i < j < k < n, D(i,j,k) = 0. When n = 2 this condition is vacuous and r must be true.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_1 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (r = true ↔ Collinear coordinates) ∧ (coordinates.val.length = 2 → r = true) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (r = true ↔ Collinear coordinates) ∧ (coordinates.val.length = 2 → r = true)) := by
    sorry

  /-- Under the preconditions, the function returns a result r (some Bool); in particular it does not fail by overflow, out-of-bounds indexing, or panic.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_2 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∃ r : Bool, check_straight_line coordinates = ok r := by
    unfold check_straight_line
    by_cases hn : coordinates.len ≤ 2#usize
    · refine ⟨true, ?_⟩
      rw [if_pos hn]
    · -- here hn : ¬ coordinates.len ≤ 2
      have hlt : ¬ (coordinates.len ≤ 2#usize) := hn
      show ∃ r, (let n := coordinates.len;
        if n ≤ 2#usize then ok true
        else do
          let v ← coordinates.index_usize 0#usize
          let x0 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 0#usize
          let y0 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v 1#usize
          let v1 ← coordinates.index_usize 1#usize
          let x1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 0#usize
          let y1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 1#usize
          let dx ← x1 - x0
          let dy ← y1 - y0
          check_straight_line_loop coordinates n x0 y0 dx dy 2#usize) = ok r
      rw [if_neg hlt]
      -- bridge: coordinates.len = coordinates.val.length
      have hlenval : (coordinates.len : ℕ) = coordinates.val.length := Slice.len_val coordinates
      -- 2 < length (from ¬ len ≤ 2)
      have h2u : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
      have hlen3 : 2 < coordinates.val.length := by
        have h2lt : (2 : ℕ) < (coordinates.len : ℕ) := Nat.lt_of_not_le hn
        rw [hlenval] at h2lt; exact h2lt
      -- lengths of the points
      have hd0 := h.dims 0 (by omega)
      have hd1 := h.dims 1 (by omega)
      have hd2 := h.dims 2 (by omega)
      have hlen_i : ∀ i : ℕ, (hi : i < coordinates.val.length) →
          ((pts coordinates).getD i []).length = (coordinates.val[i]).length := by
        intro i hi
        have he : (pts coordinates) = (pts' coordinates) := rfl
        rw [he, pts'_getD coordinates i hi, List.length_map]
      have h0 : 0 < (coordinates.val[0]).length := by
        rw [hlen_i 0 (by omega)] at hd0; omega
      have h1 : 0 < (coordinates.val[1]).length := by
        rw [hlen_i 1 (by omega)] at hd1; omega
      have h2 : 0 < (coordinates.val[2]).length := by
        rw [hlen_i 2 (by omega)] at hd2; omega
      have h01 : 1 < (coordinates.val[0]).length := by
        rw [hlen_i 0 (by omega)] at hd0; omega
      have h11 : 1 < (coordinates.val[1]).length := by
        rw [hlen_i 1 (by omega)] at hd1; omega
      have h21 : 1 < (coordinates.val[2]).length := by
        rw [hlen_i 2 (by omega)] at hd2; omega
      -- index accesses
      have h0u : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
      have h1u : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
      have hiz0 : coordinates.index_usize 0#usize = ok (coordinates.val[0]) :=
        index_usize_ok coordinates 0#usize (by rw [hlenval, h0u]; omega)
      have hiz1 : coordinates.index_usize 1#usize = ok (coordinates.val[1]) :=
        index_usize_ok coordinates 1#usize (by rw [hlenval, h1u]; omega)
      have hx0 := vec_index_ok (coordinates.val[0]) 0#usize (by simpa using h0)
      have hy0 := vec_index_ok (coordinates.val[0]) 1#usize (by simpa using h01)
      have hx1 := vec_index_ok (coordinates.val[1]) 0#usize (by simpa using h1)
      have hy1 := vec_index_ok (coordinates.val[1]) 1#usize (by simpa using h11)
      -- bounds at indices 0,1,2, relating px/py to indexed values
      have hb0 := h.x_bounds 0 (by omega)
      have hb1 := h.x_bounds 1 (by omega)
      have hy0b := h.y_bounds 0 (by omega)
      have hy1b := h.y_bounds 1 (by omega)
      have hb2 := h.x_bounds 2 (by omega)
      have hx0eq : px coordinates 0 = ((coordinates.val[0][0]'h0 : Std.I64) : ℤ) :=
        px'_eq coordinates 0 (by omega) h0
      have hy0eq : py coordinates 0 = ((coordinates.val[0][1]'h01 : Std.I64) : ℤ) :=
        py'_eq coordinates 0 (by omega) h01
      have hx1eq : px coordinates 1 = ((coordinates.val[1][0]'h1 : Std.I64) : ℤ) :=
        px'_eq coordinates 1 (by omega) h1
      have hy1eq : py coordinates 1 = ((coordinates.val[1][1]'h11 : Std.I64) : ℤ) :=
        py'_eq coordinates 1 (by omega) h11
      have hx2eq : px coordinates 2 = ((coordinates.val[2][0]'h2 : Std.I64) : ℤ) :=
        px'_eq coordinates 2 (by omega) h2
      have hy2eq : py coordinates 2 = ((coordinates.val[2][1]'h21 : Std.I64) : ℤ) :=
        py'_eq coordinates 2 (by omega) h21
      -- coordinate values as I64
      let x0 : Std.I64 := coordinates.val[0][0]'h0
      let y0 : Std.I64 := coordinates.val[0][1]'h01
      let x1 : Std.I64 := coordinates.val[1][0]'h1
      let y1 : Std.I64 := coordinates.val[1][1]'h11
      -- genuine (unwrapped) subtraction values, matching the loop's `dx`/`dy`
      have hpow : (2 : ℤ) ^ 63 = 9223372036854775808 := by norm_num
      have hxb1 : -2 ^ 63 ≤ ((x1 : ℤ) - (x0 : ℤ)) ∧ ((x1 : ℤ) - (x0 : ℤ)) < 2 ^ 63 := by
        rw [hpow]; constructor <;> linarith [hb1.1, hb0.1, hb1.2, hb0.2]
      have hyb1 : -2 ^ 63 ≤ ((y1 : ℤ) - (y0 : ℤ)) ∧ ((y1 : ℤ) - (y0 : ℤ)) < 2 ^ 63 := by
        rw [hpow]; constructor <;> linarith [hy1b.1, hy0b.1, hy1b.2, hy0b.2]
      let dxv : Std.I64 :=
        Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) ((x1 : ℤ) - (x0 : ℤ)) hxb1
      let dyv : Std.I64 :=
        Aeneas.Std.IScalar.ofIntCore (ty := Aeneas.Std.IScalarTy.I64) ((y1 : ℤ) - (y0 : ℤ)) hyb1
      have hdx_coe : ((dxv : Std.I64) : ℤ) = (x1 : ℤ) - (x0 : ℤ) := ofIntCore_coe _ _
      have hdy_coe : ((dyv : Std.I64) : ℤ) = (y1 : ℤ) - (y0 : ℤ) := ofIntCore_coe _ _
      -- reduce the index accesses in the goal
      simp only [hiz0, hiz1, hx0, hy0, hx1, hy1, bind_ok]
      -- now apply the loop lemma
      have key := check_straight_line_loop_returns_ok coordinates coordinates.len
        x0 y0 dxv dyv
        ⟨by rw [← hx0eq]; exact hb0.1, by rw [← hx0eq]; exact hb0.2⟩
        ⟨by rw [← hy0eq]; exact hy0b.1, by rw [← hy0eq]; exact hy0b.2⟩
        ⟨by rw [hdx_coe]; linarith [hb1.1, hb0.1], by rw [hdx_coe]; linarith [hb1.2, hb0.2]⟩
        ⟨by rw [hdy_coe]; linarith [hy1b.1, hy0b.1], by rw [hdy_coe]; linarith [hy1b.2, hy0b.2]⟩
        (fun j hj => by
          have := h.dims j hj; exact this)
        (fun j hj => by
          have := h.x_bounds j hj
          have heq : px' coordinates j = px coordinates j := rfl
          rw [heq]; exact this)
        (fun j hj => by
          have := h.y_bounds j hj
          have heq : py' coordinates j = py coordinates j := rfl
          rw [heq]; exact this)
        (by rw [hlenval])
        (by exact h.len_le_thousand)
        (coordinates.val.length - 2) 2#usize (by
          have h2u : ((2#usize : Std.Usize) : ℕ) = 2 := rfl
          rw [h2u, hlenval]; omega)
      obtain ⟨r, hr⟩ := key
      refine ⟨r, ?_⟩
      -- the goal's `dx`/`dy` are the result-monad subtractions of the four indexed I64 values;
      -- bridge each subtraction to `ok dxv`/`ok dyv` via `sub_ok`, using the bounds on x0,y0,x1,y1.
      have hsubx : x1 - x0 = ok dxv := by
        have hb1l : (-10000 : ℤ) ≤ ((x1 : Std.I64) : ℤ) := by
          rw [← hx1eq]; exact hb1.1
        have hb1u : ((x1 : Std.I64) : ℤ) ≤ (10000 : ℤ) := by
          rw [← hx1eq]; exact hb1.2
        have hb0l : (-10000 : ℤ) ≤ ((x0 : Std.I64) : ℤ) := by
          rw [← hx0eq]; exact hb0.1
        have hb0u : ((x0 : Std.I64) : ℤ) ≤ (10000 : ℤ) := by
          rw [← hx0eq]; exact hb0.2
        have := sub_ok x1 x0 10000 hb1l hb1u hb0l hb0u (by norm_num)
        rw [this]
      have hsuby : y1 - y0 = ok dyv := by
        have hy1l : (-10000 : ℤ) ≤ ((y1 : Std.I64) : ℤ) := by
          rw [← hy1eq]; exact hy1b.1
        have hy1u : ((y1 : Std.I64) : ℤ) ≤ (10000 : ℤ) := by
          rw [← hy1eq]; exact hy1b.2
        have hy0l : (-10000 : ℤ) ≤ ((y0 : Std.I64) : ℤ) := by
          rw [← hy0eq]; exact hy0b.1
        have hy0u : ((y0 : Std.I64) : ℤ) ≤ (10000 : ℤ) := by
          rw [← hy0eq]; exact hy0b.2
        have := sub_ok y1 y0 10000 hy1l hy1u hy0l hy0u (by norm_num)
        rw [this]
      -- reduce the goal's do-block: the two subtractions are `x1 - x0` and `y1 - y0`
      show (do
          let dx ← x1 - x0
          let dy ← y1 - y0
          check_straight_line_loop coordinates coordinates.len x0 y0 dx dy 2#usize) = ok r
      rw [hsubx, hsuby]
      simp only [bind_ok]
      exact hr

  theorem spec_2_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∃ r : Bool, check_straight_line coordinates = ok r) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, if r = false then there exist indices i,j,k with 0 <= i < j < k < n such that D(i,j,k) != 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_3 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
        ∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
          D coordinates i j k ≠ 0 := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
          ∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
            D coordinates i j k ≠ 0) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, if r = true then for every i with 0 <= i < n, (x_i - x_0)*(y_1 - y_0) = (y_i - y_0)*(x_1 - x_0).
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_4 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = true →
        ∀ i : ℕ, i < coordinates.val.length →
          (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) =
            (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = true →
          ∀ i : ℕ, i < coordinates.val.length →
            (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) =
              (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, if r = false then n >= 3 and there exists an index i with 2 <= i < n such that (x_i - x_0)*(y_1 - y_0) != (y_i - y_0)*(x_1 - x_0).
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_5 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
        3 ≤ coordinates.val.length ∧
          ∃ i : ℕ, 2 ≤ i ∧ i < coordinates.val.length ∧
            (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) ≠
              (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r → r = false →
          3 ≤ coordinates.val.length ∧
            ∃ i : ℕ, 2 ≤ i ∧ i < coordinates.val.length ∧
              (px coordinates i - px coordinates 0) * (py coordinates 1 - py coordinates 0) ≠
                (py coordinates i - py coordinates 0) * (px coordinates 1 - px coordinates 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, for every permutation pi of {0,...,n-1}, r = true if and only if for every a,b,c with 0 <= a < b < c < n, D(pi(a), pi(b), pi(c)) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_6 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        ∀ π : Equiv.Perm (Fin coordinates.val.length),
          (r = true ↔
            ∀ a b c : Fin coordinates.val.length, a < b → b < c →
              D coordinates (π a) (π b) (π c) = 0) := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          ∀ π : Equiv.Perm (Fin coordinates.val.length),
            (r = true ↔
              ∀ a b c : Fin coordinates.val.length, a < b → b < c →
                D coordinates (π a) (π b) (π c) = 0)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, for every pair of integers (u,v) such that -10000 <= x_i + u <= 10000 and -10000 <= y_i + v <= 10000 for all i with 0 <= i < n, r = true if and only if the translated points (x_i + u, y_i + v) are collinear, i.e., for every 0 <= i < j < k < n, ((x_j + u) - (x_i + u))*((y_k + v) - (y_i + v)) - ((y_j + v) - (y_i + v))*((x_k + u) - (x_i + u)) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_7 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        ∀ u v : ℤ,
          (∀ i : ℕ, i < coordinates.val.length →
            -10000 ≤ px coordinates i + u ∧ px coordinates i + u ≤ 10000) →
          (∀ i : ℕ, i < coordinates.val.length →
            -10000 ≤ py coordinates i + v ∧ py coordinates i + v ≤ 10000) →
          (r = true ↔ CollinearShift coordinates u v) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          ∀ u v : ℤ,
            (∀ i : ℕ, i < coordinates.val.length →
              -10000 ≤ px coordinates i + u ∧ px coordinates i + u ≤ 10000) →
            (∀ i : ℕ, i < coordinates.val.length →
              -10000 ≤ py coordinates i + v ∧ py coordinates i + v ≤ 10000) →
            (r = true ↔ CollinearShift coordinates u v)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Whenever the function returns a result r, r = true if and only if the reflected points (y_i, x_i) are collinear, i.e., for every 0 <= i < j < k < n, (y_j - y_i)*(x_k - x_i) - (x_j - x_i)*(y_k - y_i) = 0.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_8 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (r = true ↔ CollinearSwap coordinates) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (r = true ↔ CollinearSwap coordinates)) := by
    sorry

  /-- Let n = len(coordinates). For 0 <= i < n let x_i = coordinates[i][0] and y_i = coordinates[i][1]. Define D(i,j,k) = (x_j - x_i)*(y_k - y_i) - (y_j - y_i)*(x_k - x_i). Whenever the function returns a result r, if there exist indices i,j,k with 0 <= i < j < k < n such that D(i,j,k) != 0, then r = false.
    Preconditions: 2 <= len(coordinates) <= 1000; for every i with 0 <= i < len(coordinates), len(coordinates[i]) = 2, -10000 <= coordinates[i][0] <= 10000, and -10000 <= coordinates[i][1] <= 10000; for every i,j with 0 <= i < j < len(coordinates), not (coordinates[i][0] = coordinates[j][0] and coordinates[i][1] = coordinates[j][1]). -/
  theorem spec_9 (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates) :
      ∀ r : Bool, check_straight_line coordinates = ok r →
        (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
            D coordinates i j k ≠ 0) →
          r = false := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (coordinates : Slice (alloc.vec.Vec Std.I64)) (h : Pre coordinates), ∀ r : Bool, check_straight_line coordinates = ok r →
          (∃ i j k : ℕ, i < j ∧ j < k ∧ k < coordinates.val.length ∧
              D coordinates i j k ≠ 0) →
            r = false) := by
    sorry

  end AegisSpec.CheckStraightLine
