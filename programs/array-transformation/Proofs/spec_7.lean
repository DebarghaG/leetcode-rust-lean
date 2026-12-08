import Aegis.TransformArray.Code.Funs

/-
Proof of `spec_7` (array-transformation).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.TransformArray.transform_array`

LeetCode problem `array-transformation`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.TransformArray

open Aegis.TransformArray

def arrVals (arr : Slice Std.I64) : List Int := arr.val.map (fun x => x.val)

def resVals (r : alloc.vec.Vec Std.I64) : List Int := r.val.map (fun x => x.val)

def window? (a : List Int) (i : Nat) : Option (Int × Int × Int) :=
  if i = 0 then none
  else
    match a[i - 1]?, a[i]?, a[i + 1]? with
    | some l, some x, some r => some (l, x, r)
    | _, _, _ => none

def IsStrictMin (x l r : Int) : Prop := x < l ∧ x < r

def IsStrictMax (x l r : Int) : Prop := l < x ∧ r < x

def NotStrictExtremum (x l r : Int) : Prop := ¬ IsStrictMin x l r ∧ ¬ IsStrictMax x l r

def Between (x l r : Int) : Prop := min l r ≤ x ∧ x ≤ max l r

def step (a : List Int) : List Int :=
  List.ofFn (fun i : Fin a.length =>
    match window? a i.val with
    | some (l, x, r) =>
      if x < l ∧ x < r then x + 1
      else if l < x ∧ r < x then x - 1
      else x
    | none => a.get i)

def listMin : List Int → Int
  | [] => 0
  | x :: rest => rest.foldl min x

def listMax : List Int → Int
  | [] => 0
  | x :: rest => rest.foldl max x

def threePoint (a0 a1 a2 : Int) : Int :=
  if a1 < min a0 a2 then min a0 a2
  else if max a0 a2 < a1 then max a0 a2
  else a1

/-- The function returns a result r such that len(r) = len(arr) and there exists a non-negative integer K with the property that for every integer k >= K, step^k(arr) = r, where step is the day operation defined as follows: for an array a of length n, step(a) is the array b of length n with b[0] = a[0], b[n-1] = a[n-1], and for each i with 0 < i < n-1, b[i] = a[i]+1 if a[i] < a[i-1] and a[i] < a[i+1]; b[i] = a[i]-1 if a[i] > a[i-1] and a[i] > a[i+1]; and b[i] = a[i] otherwise. Equivalently, r is the unique array that is eventually reached by iterating step from arr and is a fixed point of step.
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_1 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        (resVals r).length = (arrVals arr).length ∧
          step (resVals r) = resVals r ∧
            ∃ K : Nat, ∀ k : Nat, K ≤ k → (step^[k]) (arrVals arr) = resVals r := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        (resVals r).length = (arrVals arr).length ∧
          step (resVals r) = resVals r ∧
            ∃ K : Nat, ∀ k : Nat, K ≤ k → (step^[k]) (arrVals arr) = resVals r) := by
  sorry

/-- The function returns a result r; it does not fail (no panic, no arithmetic overflow, no out-of-bounds access).
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_2 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64, transform_array arr = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64, transform_array arr = ok r) := by
  sorry

/-- For every i with 0 <= i < len(r), min(arr) <= r[i] <= max(arr), where min(arr) and max(arr) denote the minimum and maximum values in the initial array arr.
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_3 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        ∀ (i : Nat) (x : Int),
          (resVals r)[i]? = some x → listMin (arrVals arr) ≤ x ∧ x ≤ listMax (arrVals arr) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        ∀ (i : Nat) (x : Int),
          (resVals r)[i]? = some x → listMin (arrVals arr) ≤ x ∧ x ≤ listMax (arrVals arr)) := by
  sorry

/-- r[0] = arr[0] and r[len(arr)-1] = arr[len(arr)-1].
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_4 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        (resVals r)[0]? = (arrVals arr)[0]? ∧
          (resVals r)[(arrVals arr).length - 1]? = (arrVals arr)[(arrVals arr).length - 1]? := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        (resVals r)[0]? = (arrVals arr)[0]? ∧
          (resVals r)[(arrVals arr).length - 1]? = (arrVals arr)[(arrVals arr).length - 1]?) := by
  sorry

/-- step(r) = r, where step is the day operation defined in spec_1. Equivalently, for every i with 0 < i < len(r)-1, r[i] is between r[i-1] and r[i+1] inclusive, i.e., neither (r[i] < r[i-1] and r[i] < r[i+1]) nor (r[i] > r[i-1] and r[i] > r[i+1]) holds.
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_5 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        step (resVals r) = resVals r ∧
          ∀ (i : Nat) (l x u : Int),
            window? (resVals r) i = some (l, x, u) → Between x l u := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        step (resVals r) = resVals r ∧
          ∀ (i : Nat) (l x u : Int),
            window? (resVals r) i = some (l, x, u) → Between x l u) := by
  sorry

/-- There exists a non-negative integer k and a sequence of arrays a_0, a_1, ..., a_k such that a_0 = arr, a_{j+1} = step(a_j) for every j with 0 <= j < k, and a_k = r, where step is the day operation defined in spec_1.
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_6 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧ ∃ k : Nat, (step^[k]) (arrVals arr) = resVals r := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧ ∃ k : Nat, (step^[k]) (arrVals arr) = resVals r) := by
  sorry

end AegisSpec.TransformArray

section -- inlined from Aegis.TransformArray.LoopChar

/-!
# Loop characterizations for `transform_array`

Helper lemmas used to prove the specifications.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace Aegis.TransformArray

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

/-- One-step unfolding of an `Aeneas.Std.loop`. -/
theorem loop_step {α β : Type} [Lean.Order.CCPO (α → Result β)]
    (body : α → Result (ControlFlow α β)) (init : α) :
    Aeneas.Std.loop body init =
      (do let r ← body init
          match r with
          | cont x => Aeneas.Std.loop body x
          | done x => ok x) := by
  conv_lhs => unfold Aeneas.Std.loop
  rfl

/-- Pushing an element appends it to the value list. -/
theorem vec_push_val {α : Type} (v : alloc.vec.Vec α) (x : α) (hb : v.length + 1 ≤ U32.max) :
    ∃ w : alloc.vec.Vec α, v.push x = ok w ∧ w.val = v.val ++ [x] := by
  have hc : decide (v.length + 1 ≤ U32.max) = true := by
    rw [decide_eq_true_eq]; exact hb
  have hcond : (decide ((v.length) + 1 ≤ U32.max) || decide ((v.length) + 1 ≤ Usize.max)) = true := by
    rw [hc]; rfl
  unfold alloc.vec.Vec.push
  simp only [hcond]
  refine ⟨_, rfl, ?_⟩
  show (↑(Slice.from (v.val.concat x) _)) = v.val ++ [x]
  rw [Slice.from_val, List.concat_eq_append]

/-- Indexing a slice in bounds. -/
theorem slice_index_usize_eq {α : Type} (arr : Slice α) (i : Usize)
    (h : i.val < arr.val.length) :
    arr.index_usize i = ok (arr.val[i.val]) := by
  unfold Slice.index_usize
  have key : arr[i]? = some (arr.val[i.val]) := by
    rw [show arr[i]? = arr.val[i.val]? from rfl, List.getElem?_eq_getElem h]
  rw [key]

/-- Indexing a vec in bounds. -/
theorem vec_index_eq {v : alloc.vec.Vec Std.I64} (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
      = ok (v.val[i.val]) := by
  have key : v.slice[i]? = some (v.val[i.val]) := by
    have hlen : i.val < v.slice.val.length := by
      rw [show v.slice.val = v.val from rfl]; exact h
    have h2 : v.slice.val[i.val]? = some (v.val[i.val]) := by
      rw [List.getElem?_eq_getElem hlen]
      rfl
    rw [show v.slice[i]? = v.slice.val[i.val]? from rfl, h2]
    rfl
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice
    core.slice.index.Usize.index
  show v.slice.index_usize i = _
  rw [Slice.index_usize, key]

theorem slice_len_eq (arr : Slice Std.I64) : (Slice.len arr).val = arr.val.length := rfl

/-- The scalar step `idx + 1#usize` as a `Result`, with the expected value. -/
theorem step_usize_eq (idx : Std.Usize) (h : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (idx + 1#usize : Result Std.Usize)
      = ok (⟨idx.val + 1, h⟩ : Std.Usize) := by
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt,
    UScalar.check_bounds, UScalar.ofNatCore]
  split
  · rfl
  · rename_i hbad
    have hP : decide (idx.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true := by
      rw [decide_eq_true_eq]; exact h
    exact (hbad hP).elim

/-- Characterization of loop0: it pushes `arr[idx], arr[idx+1], ...` onto `cur`. -/
theorem transform_array_loop0_char (arr : Slice Std.I64) :
    ∀ (m : Nat) (n : Usize) (cur : alloc.vec.Vec Std.I64) (idx : Usize),
      idx.val ≤ n.val →
      n.val ≤ arr.val.length →
      n.val + 1 < 2 ^ UScalarTy.Usize.numBits →
      cur.val.length + (n.val - idx.val) ≤ U32.max →
      n.val - idx.val = m →
      ∃ w : alloc.vec.Vec Std.I64,
        transform_array_loop0 arr n cur idx = ok w ∧
          w.val = cur.val ++ (arr.val.take n.val).drop idx.val := by
  intro m
  induction m with
  | zero =>
    intro n cur idx hle hn_le hbits hbound hm
    -- idx.val = n.val
    have hidx : idx.val = n.val := by omega
    -- body returns done cur
    have hlt : ¬ (idx < n) := by
      intro hc
      have : idx.val < n.val := hc
      omega
    refine ⟨cur, ?_, ?_⟩
    · show transform_array_loop0 arr n cur idx = ok cur
      conv_lhs => unfold transform_array_loop0; rw [loop_step]
      simp only [transform_array_loop0.body, if_neg hlt]
      simp only [Std.pure_bind]
    · show cur.val = cur.val ++ (arr.val.take n.val).drop idx.val
      rw [hidx, List.drop_take_self, List.append_nil]
  | succ k ih =>
    intro n cur idx hle hn_le hbits hbound hm
    -- idx.val < n.val
    have hidx_lt : idx.val < n.val := by omega
    have hidx_arr : idx.val < arr.val.length := by omega
    -- the next index value and its bound
    have hstep_lt : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits := by omega
    -- the next index
    set nextIdx : Std.Usize := ⟨idx.val + 1, hstep_lt⟩ with hnextIdx
    have hnext_val : nextIdx.val = idx.val + 1 := rfl
    -- push reduces
    have hpush : ∃ w : alloc.vec.Vec Std.I64,
        cur.push (arr.val[idx.val]) = ok w ∧ w.val = cur.val ++ [arr.val[idx.val]] := by
      apply vec_push_val
      have h1 : cur.length = cur.val.length := rfl
      have h2 : 1 ≤ n.val - idx.val := by omega
      omega
    obtain ⟨cur1, hcur1, hcur1val⟩ := hpush
    -- IH hypotheses
    have hle1 : nextIdx.val ≤ n.val := by rw [hnext_val]; omega
    have hbound1 : cur1.val.length + (n.val - nextIdx.val) ≤ U32.max := by
      have hlen : cur1.val.length = cur.val.length + 1 := by
        rw [hcur1val, List.length_append, List.length_singleton]
      rw [hnext_val] at *
      have hge : idx.val + 1 ≤ n.val := by omega
      have heq2 : n.val - (idx.val + 1) = n.val - idx.val - 1 := by omega
      rw [hlen]
      omega
    have hm1 : n.val - nextIdx.val = k := by rw [hnext_val]; omega
    obtain ⟨w, hw, hwval⟩ := ih n cur1 nextIdx hle1 hn_le hbits hbound1 hm1
    -- reduce the body one step
    have hbody : transform_array_loop0.body arr n cur idx
        = ok (cont (cur1, nextIdx)) := by
      have hstep : (idx + 1#usize : Result Std.Usize) = ok nextIdx :=
        step_usize_eq idx hstep_lt
      unfold transform_array_loop0.body
      rw [if_pos (show idx < n from hidx_lt)]
      rw [slice_index_usize_eq arr idx hidx_arr]
      simp only [Std.pure_bind]
      rw [hcur1, hstep]
      simp only [Std.pure_bind]
    -- the loop equation
    have heq : transform_array_loop0 arr n cur idx = ok w := by
      conv_lhs => unfold transform_array_loop0; rw [loop_step]
      dsimp only [transform_array_loop0]
      rw [hbody]
      simp only [Std.pure_bind]
      exact hw
    refine ⟨w, heq, ?_⟩
    rw [hwval, hcur1val]
    rw [List.append_assoc]
    congr 1
    have hlen_take : idx.val < (arr.val.take n.val).length := by
      rw [List.length_take]; omega
    have htake : (arr.val.take n.val)[idx.val] = arr.val[idx.val] := by
      rw [List.getElem_take]
    have hcd := List.getElem_cons_drop hlen_take
    rw [htake] at hcd
    exact hcd

/-- `1 < 2 ^ numBits` for the Usize width. -/
theorem one_lt_two_pow_numBits : (1 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := by simp
  rw [hb]
  have h32 := System.Platform.le_numBits
  have : (1:Nat) ≤ System.Platform.numBits := by omega
  calc (1:Nat) < 2^1 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) this

/-- Small naturals are below `2 ^ numBits`. -/
theorem small_lt_two_pow (m : Nat) (hm : m ≤ 101) : m < 2 ^ UScalarTy.Usize.numBits := by
  have hb : UScalarTy.Usize.numBits = System.Platform.numBits := by simp
  rw [hb]
  have h32 := System.Platform.le_numBits
  calc m ≤ 101 := hm
    _ < 2 ^ 7 := by norm_num
    _ ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The scalar step `idx + 1#usize` as a `Result`, with the expected value. -/
theorem step_usize_add (idx : Std.Usize) (h : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (idx + 1#usize : Result Std.Usize) = ok ⟨idx.val + 1, h⟩ := by
  simp only [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    UScalar.ofNatCore]
  split
  · rfl
  · rename_i hbad
    have hP : decide (idx.val + 1 < 2 ^ UScalarTy.Usize.numBits) = true := by
      rw [decide_eq_true_eq]; exact h
    exact (hbad hP).elim

/-- The scalar step `i - 1#usize` as a `Result`, with the expected value. -/
theorem step_usize_sub (i : Std.Usize) (hi : 1 ≤ i.val) (h : i.val - 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i - 1#usize : Result Std.Usize) = ok ⟨i.val - 1, h⟩ := by
  conv_lhs => rw [show (1#usize : Std.Usize) = (⟨1, by
    have := one_lt_two_pow_numBits; omega⟩ : Std.Usize) from rfl]
  simp only [HSub.hSub, UScalar.sub, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
    UScalar.ofNatCore]
  split_ifs with hc
  · exact absurd (show i.val < 1 from hc) (by omega)
  · apply congrArg
    apply congrArg
    show BitVec.ofNat UScalarTy.Usize.numBits (i.val - 1)
      = BitVec.ofNatLT (i.val - 1) h
    exact (BitVec.ofNatLT_eq_ofNat h).symm

/-- The three-point logic reduces to the unchanged value when `x` is not a strict
    extremum relative to `left` and `right`. -/
theorem threePoint_body (x l r : Std.I64) (changed : Bool)
    (h1 : ¬ (x < l ∧ x < r)) (h2 : ¬ (l < x ∧ r < x)) :
    (if x < l
      then (if x < r
            then do let y1 ← x + 1#i64; ok (true, y1)
            else if x > l
              then (if x > r
                    then do let y1 ← x - 1#i64; ok (true, y1)
                    else ok (changed, x))
              else ok (changed, x))
      else (if x > l
            then (if x > r
                  then do let y1 ← x - 1#i64; ok (true, y1)
                  else ok (changed, x))
            else ok (changed, x)))
      = ok (changed, x) := by
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 <;>
    first
      | rfl
      | (exfalso; exact h1 ⟨by assumption, by assumption⟩)
      | (exfalso; exact h2 ⟨by assumption, by assumption⟩)
      | (first | exact h1 ⟨c1, c2⟩ | exact h2 ⟨c1, c2⟩)

/-- Characterization of loop1_loop0: starting at index `i` (with `next = cur.take i`),
    it pushes the unchanged values `cur[i], cur[i+1], ..., cur[n-2]`, returning
    `(false, cur.take n)` when the array has no strict interior extremum. -/
theorem loop1_loop0_char (n : Std.Usize) (cur : alloc.vec.Vec Std.I64)
    (h_n_le : n.val ≤ 100) (h_cur_len : n.val ≤ cur.val.length)
    (h_noext : ∀ (k : Nat), 1 ≤ k → k + 1 < n.val →
        match cur.val[k-1]?, cur.val[k]?, cur.val[k+1]? with
          | some l, some x, some r =>
            ¬ (x.val < l.val ∧ x.val < r.val) ∧ ¬ (l.val < x.val ∧ r.val < x.val)
          | _, _, _ => True) :
    ∀ (m : Nat) (next : alloc.vec.Vec Std.I64) (i : Std.Usize),
      next.val = cur.val.take i.val → 1 ≤ i.val → i.val < n.val →
      n.val - i.val = m →
      ∃ w : Bool × alloc.vec.Vec Std.I64,
        transform_array_loop1_loop0 n cur false next i = ok w ∧
          w.1 = false ∧ w.2.val = cur.val.take (n.val - 1) := by
  intro m
  induction m with
  | zero =>
    intro next i hnext hi1 hin hm
    -- n.val - i.val = 0 with i.val < n.val is impossible
    omega
  | succ k ih =>
    intro next i hnext hi1 hin hm
    have hidx_lt : i.val < n.val := hin
    -- Two sub-cases: either i.val + 1 = n.val (done immediately), or i.val + 1 < n.val (recurse).
    by_cases hcase : i.val + 1 = n.val
    · -- done immediately: body returns next unchanged = cur.take i = cur.take (n-1)
      have hbits_add : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
        small_lt_two_pow (i.val + 1) (by omega)
      have hstep : (i + 1#usize : Result Std.Usize)
          = ok (⟨i.val + 1, hbits_add⟩ : Std.Usize) :=
        step_usize_add i hbits_add
      have hlt : ¬ ((⟨i.val + 1, hbits_add⟩ : Std.Usize) < n) := by
        intro hc
        have : i.val + 1 < n.val := hc
        omega
      refine ⟨(false, next), ?_, rfl, ?_⟩
      · conv_lhs => unfold transform_array_loop1_loop0; rw [loop_step]
        dsimp only [transform_array_loop1_loop0]
        have hbody : transform_array_loop1_loop0.body n cur false next i
            = ok (done (false, next)) := by
          unfold transform_array_loop1_loop0.body
          rw [hstep]
          simp only [Std.pure_bind]
          rw [if_neg hlt]
        rw [hbody]
        simp only [Std.pure_bind]
      · rw [hnext]; congr 1; omega
    · -- i.val + 1 < n.val: process index i and recurse
      have hi1n : i.val + 1 < n.val := by omega
      -- bounds for reading
      have hnlen : n.val ≤ cur.val.length := h_cur_len
      have hxn : i.val < cur.val.length := by
        have h1 := hidx_lt; have h2 := hnlen; omega
      have hi2n : i.val - 1 < cur.val.length := by
        have h1 := hidx_lt; have h2 := hnlen; omega
      have hi1n' : i.val + 1 < cur.val.length := by
        have h1 := hidx_lt; have h2 := hnlen; omega
      have hbits_add : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
        small_lt_two_pow (i.val + 1) (by omega)
      have hbits_sub : i.val - 1 < 2 ^ UScalarTy.Usize.numBits :=
        small_lt_two_pow (i.val - 1) (by omega)
      -- no-extremum at index i
      have hne := h_noext i.val hi1 hi1n
      -- the three-point value: y = cur[i]
      set x : Std.I64 := cur.val[i.val] with hx
      set leftv : Std.I64 := cur.val[i.val - 1] with hleft
      set rightv : Std.I64 := cur.val[i.val + 1] with hright
      have hxopt : cur.val[i.val]? = some x := List.getElem?_eq_getElem hxn
      have hlopt : cur.val[i.val - 1]? = some leftv := List.getElem?_eq_getElem hi2n
      have hropt : cur.val[i.val + 1]? = some rightv := List.getElem?_eq_getElem hi1n'
      rw [hxopt, hlopt, hropt] at hne
      simp only at hne
      -- index reads
      have hidx_x : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) cur i
          = ok x := vec_index_eq i hxn
      have hidx_left : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) cur
          (⟨i.val - 1, hbits_sub⟩ : Std.Usize) = ok leftv :=
        vec_index_eq (⟨i.val - 1, hbits_sub⟩ : Std.Usize) hi2n
      have hidx_right : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) cur
          (⟨i.val + 1, hbits_add⟩ : Std.Usize) = ok rightv :=
        vec_index_eq (⟨i.val + 1, hbits_add⟩ : Std.Usize) hi1n'
      -- push next x
      have hpush : ∃ w : alloc.vec.Vec Std.I64,
          next.push x = ok w ∧ w.val = next.val ++ [x] := by
        apply vec_push_val
        have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
        have hlen : next.length = i.val := by
          rw [show next.length = next.val.length from rfl, hnext, List.length_take]
          exact min_eq_left (by omega)
        omega
      obtain ⟨next1, hnext1, hnext1val⟩ := hpush
      -- recurse at i+1
      set nextIdx : Std.Usize := ⟨i.val + 1, hbits_add⟩ with hnextIdx
      have hnextIdx_val : nextIdx.val = i.val + 1 := rfl
      have hle1 : nextIdx.val < n.val := by rw [hnextIdx_val]; omega
      have hnext_len : next.val.length = i.val := by
        rw [hnext, List.length_take]; exact min_eq_left (by omega)
      have hbound1 : next1.val.length + (n.val - nextIdx.val) ≤ U32.max := by
        have hlen : next1.val.length = next.val.length + 1 := by
          rw [hnext1val, List.length_append, List.length_singleton]
        have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
        rw [hlen, hnext_len, hnextIdx_val]
        have hle : next.val.length + 1 + (n.val - (i.val + 1)) ≤ 4294967295 := by
          have := h_n_le; omega
        omega
      have hm1 : n.val - nextIdx.val = k := by
        rw [hnextIdx_val]; omega
      have htake : next1.val = cur.val.take nextIdx.val := by
        rw [hnext1val, hnext, hnextIdx_val, List.take_add_one, hxopt]
        rfl
      have hi1_next : 1 ≤ nextIdx.val := by rw [hnextIdx_val]; omega
      obtain ⟨w, hw, hw1, hw2⟩ := ih next1 nextIdx htake hi1_next hle1 hm1
      -- reduce body one step
      have hbody : transform_array_loop1_loop0.body n cur false next i
          = ok (cont (false, next1, nextIdx)) := by
        unfold transform_array_loop1_loop0.body
        simp only [step_usize_add i hbits_add, step_usize_sub i hi1 hbits_sub,
          Std.pure_bind]
        rw [if_pos (show ((⟨i.val + 1, hbits_add⟩ : Std.Usize)) < n from by
          omega)]
        rw [hidx_x, hidx_left, hidx_right]
        simp only [Std.pure_bind]
        -- three-point reduces to ok(false, x)
        rw [threePoint_body x leftv rightv false (fun ⟨ha, hb⟩ => hne.1 ⟨ha, hb⟩)
          (fun ⟨ha, hb⟩ => hne.2 ⟨ha, hb⟩)]
        simp only [Std.pure_bind]
        show (do let next1 ← next.push x; ok (cont (false, next1, nextIdx)))
            = ok (cont (false, next1, nextIdx))
        rw [hnext1]
        simp only [Std.pure_bind]
      have heq : transform_array_loop1_loop0 n cur false next i = ok w := by
        conv_lhs => unfold transform_array_loop1_loop0; rw [loop_step]
        dsimp only [transform_array_loop1_loop0]
        rw [hbody]
        simp only [Std.pure_bind]
        exact hw
      refine ⟨w, heq, hw1, ?_⟩
      rw [hw2]

/-- Characterization of loop1: given `cur` of length `n.val ≥ 3`, with no interior
    extremum, it returns `cur` unchanged. -/
theorem loop1_char (n : Std.Usize) (cur : alloc.vec.Vec Std.I64)
    (h_n_ge : 3 ≤ n.val) (h_n_le : n.val ≤ 100) (h_cur_len : cur.val.length = n.val)
    (h_noext : ∀ (k : Nat), 1 ≤ k → k + 1 < n.val →
        match cur.val[k-1]?, cur.val[k]?, cur.val[k+1]? with
          | some l, some x, some r =>
            ¬ (x.val < l.val ∧ x.val < r.val) ∧ ¬ (l.val < x.val ∧ r.val < x.val)
          | _, _, _ => True) :
    transform_array_loop1 n cur true = ok cur := by
  -- first index value bounds
  have hbits0 : (0 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    have := one_lt_two_pow_numBits; omega
  have hbitsn1 : n.val - 1 < 2 ^ UScalarTy.Usize.numBits :=
    small_lt_two_pow (n.val - 1) (by omega)
  -- the initial next = push new cur[0]
  have hidx0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) cur
      (0#usize) = ok (cur.val[0]) := by
    have hb : (0#usize : Std.Usize).val < cur.val.length := by
      simp only [show (0#usize : Std.Usize).val = 0 from rfl]; omega
    exact vec_index_eq (0#usize) hb
  have hpush0 : ∃ w : alloc.vec.Vec Std.I64,
      (alloc.vec.Vec.new Std.I64).push cur.val[0] = ok w ∧ w.val = [] ++ [cur.val[0]] := by
    apply vec_push_val
    have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
    have hnz : (alloc.vec.Vec.new Std.I64).length = 0 := by
      simp [alloc.vec.Vec.new]
    omega
  obtain ⟨next0, hnext0, hnext0val⟩ := hpush0
  -- apply loop1_loop0_char with i = 1
  have hnext0_take : next0.val = cur.val.take (1 : Nat) := by
    have hne : 0 < cur.val.length := by omega
    have htake : cur.val.take (1 : Nat) = [cur.val[0]] := by
      have := List.take_one_drop_eq_of_lt_length (l := cur.val) (n := 0) hne
      simpa using this
    rw [hnext0val, htake]; simp
  have hone_val : (1#usize : Std.Usize).val = 1 := rfl
  have hin : (1 : Nat) < n.val := by omega
  have hbound0 : next0.val.length + (n.val - (1#usize).val) ≤ U32.max := by
    have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
    have hlen : next0.val.length = 1 := by rw [hnext0val]; simp
    omega
  obtain ⟨w, hw, hw1, hw2⟩ :=
    loop1_loop0_char n cur h_n_le (by omega) h_noext
      (n.val - 1) next0 (1#usize) hnext0_take (by rw [hone_val]) hin (by rw [hone_val])
  -- changed1 = false, so the loop terminates after one more iteration
  -- push cur[n-1] onto w.2
  have hidxn1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) cur
      (⟨n.val - 1, hbitsn1⟩ : Std.Usize) = ok (cur.val[n.val - 1]) :=
    vec_index_eq (⟨n.val - 1, hbitsn1⟩ : Std.Usize) (by
      show n.val - 1 < cur.val.length; omega)
  have hpushn1 : ∃ w2 : alloc.vec.Vec Std.I64,
      w.2.push (cur.val[n.val - 1]) = ok w2 ∧ w2.val = w.2.val ++ [cur.val[n.val - 1]] := by
    apply vec_push_val
    have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
    have hone : (1#usize : Std.Usize).val = 1 := rfl
    have hlen : w.2.length = n.val - 1 := by
      rw [show w.2.length = w.2.val.length from rfl, hw2, List.length_take]; omega
    omega
  obtain ⟨next2, hnext2, hnext2val⟩ := hpushn1
  -- now reduce loop1
  conv_lhs => unfold transform_array_loop1; rw [loop_step]
  dsimp only [transform_array_loop1]
  -- body with changed = true
  have hbody : transform_array_loop1.body n cur true
      = ok (cont (next2, false)) := by
    unfold transform_array_loop1.body
    rw [if_pos rfl]
    rw [hidx0]
    simp only [Std.pure_bind]
    rw [show (alloc.vec.Vec.new Std.I64).push cur.val[0] = ok next0 from hnext0]
    simp only [Std.pure_bind]
    rw [show transform_array_loop1_loop0 n cur false next0 (1#usize) = ok w from hw]
    simp only [Std.pure_bind]
    rw [step_usize_sub n (by omega) hbitsn1]
    simp only [Std.pure_bind]
    rw [hidxn1]
    simp only [Std.pure_bind]
    show (do let next2 ← w.2.push (cur.val[n.val - 1]); ok (cont (next2, w.1)))
        = ok (cont (next2, false))
    rw [show w.2.push (cur.val[n.val - 1]) = ok next2 from hnext2]
    simp only [Std.pure_bind]
    rw [hw1]
  -- next2.val = cur.val
  have hnext2_eq : next2.val = cur.val := by
    rw [hnext2val, hw2]
    have hlen : n.val - 1 < cur.val.length := by omega
    rw [List.take_append_getElem hlen]
    rw [show n.val - 1 + 1 = n.val from by omega, List.take_of_length_le (by omega)]
  -- the loop equation for loop1
  rw [hbody]
  simp only [Std.pure_bind]
  -- goal: loop body (next2, false) = ok cur
  rw [loop_step (fun x => transform_array_loop1.body n x.1 x.2) (next2, false)]
  have hbody2 : transform_array_loop1.body n next2 false = ok (done next2) := by
    unfold transform_array_loop1.body
    rw [if_neg (by simp)]
  rw [hbody2]
  simp only [Std.pure_bind]
  exact congrArg ok (by
    apply alloc.vec.Vec.ext
    exact hnext2_eq)

end Aegis.TransformArray

end -- Aegis.TransformArray.LoopChar

namespace AegisSpec.TransformArray
open Aegis.TransformArray

/-- r = arr.
  Preconditions: len(arr) >= 3, len(arr) <= 100, for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100, and additionally for every i with 0 < i < len(arr)-1, arr[i] is between arr[i-1] and arr[i+1] inclusive (i.e., arr has no strict local extremum). -/
theorem spec_7 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100)
    (h_no_ext : ∀ (i : Nat) (l x r : Int),
      window? (arrVals arr) i = some (l, x, r) → NotStrictExtremum x l r) :
    ∃ r : alloc.vec.Vec Std.I64, transform_array arr = ok r ∧ resVals r = arrVals arr := by
  -- length facts
  have hlen_eq : (Slice.len arr).val = arr.val.length := slice_len_eq arr
  have hlen_map : (arrVals arr).length = arr.val.length := by
    unfold arrVals; rw [List.length_map]
  have h_len_ge' : 3 ≤ (Slice.len arr).val := by rw [hlen_eq, ← hlen_map]; exact h_len_ge
  have h_len_le' : (Slice.len arr).val ≤ 100 := by rw [hlen_eq, ← hlen_map]; exact h_len_le
  -- bounds
  have hbitsn1 : (Slice.len arr).val - 1 < 2 ^ UScalarTy.Usize.numBits :=
    small_lt_two_pow ((Slice.len arr).val - 1) (by omega)
  have hbitsn1' : (Slice.len arr).val + 1 < 2 ^ UScalarTy.Usize.numBits :=
    small_lt_two_pow ((Slice.len arr).val + 1) (by omega)
  have hbits0 : (0 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
    have := one_lt_two_pow_numBits; omega
  -- loop0 characterization: fill cur with arr
  obtain ⟨cur, hcur_eq, hcur_val⟩ :=
    transform_array_loop0_char arr (Slice.len arr).val (Slice.len arr)
      (alloc.vec.Vec.new Std.I64) (0#usize)
      (by simp) (by rw [hlen_eq]) hbitsn1'
      (by
        have hnz : (alloc.vec.Vec.new Std.I64).length = 0 := by
          simp [alloc.vec.Vec.new]
        have hU32 : U32.max = 4294967295 := by rw [Aeneas.Std.U32.max_eq]
        simp only [show (0#usize : Std.Usize).val = 0 from rfl, hnz, hlen_eq]
        omega)
      rfl
  -- cur.val = arr.val
  have hcur_arr : cur.val = arr.val := by
    rw [hcur_val]
    have hnz : (alloc.vec.Vec.new Std.I64).val = [] := by simp [alloc.vec.Vec.new]
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, hnz,
      List.nil_append]
    rw [List.take_of_length_le (by rw [hlen_eq])]
  -- no-extremum hypothesis for cur
  have h_noext_cur : ∀ (k : Nat), 1 ≤ k → k + 1 < (Slice.len arr).val →
      match cur.val[k - 1]?, cur.val[k]?, cur.val[k + 1]? with
        | some l, some x, some r =>
          ¬ (x.val < l.val ∧ x.val < r.val) ∧ ¬ (l.val < x.val ∧ r.val < x.val)
        | _, _, _ => True := by
    intro k hk1 hk2
    have hk2' : k + 1 < arr.val.length := by rw [← hlen_eq]; exact hk2
    have hidx1 : k - 1 < arr.val.length := by omega
    have hidx2 : k < arr.val.length := by omega
    have hidx3 : k + 1 < arr.val.length := by omega
    have hk0 : k ≠ 0 := by omega
    -- bounds for cur (same as arr since cur.val = arr.val)
    have hidx1c : k - 1 < cur.val.length := by rw [hcur_arr]; exact hidx1
    have hidx2c : k < cur.val.length := by rw [hcur_arr]; exact hidx2
    have hidx3c : k + 1 < cur.val.length := by rw [hcur_arr]; exact hidx3
    -- the three getElem? on cur are some
    have hc1 : cur.val[k - 1]? = some (cur.val[k - 1]) := List.getElem?_eq_getElem hidx1c
    have hc2 : cur.val[k]? = some (cur.val[k]) := List.getElem?_eq_getElem hidx2c
    have hc3 : cur.val[k + 1]? = some (cur.val[k + 1]) := List.getElem?_eq_getElem hidx3c
    -- relate to window? on arrVals arr
    have hmatch : window? (arrVals arr) k
        = some ((cur.val[k - 1]).val, (cur.val[k]).val, (cur.val[k + 1]).val) := by
      unfold window? arrVals
      rw [if_neg hk0]
      have ha1 : (arr.val.map (fun x => x.val))[k - 1]? = some ((arr.val[k - 1]).val) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx1]; rfl
      have ha2 : (arr.val.map (fun x => x.val))[k]? = some ((arr.val[k]).val) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx2]; rfl
      have ha3 : (arr.val.map (fun x => x.val))[k + 1]? = some ((arr.val[k + 1]).val) := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hidx3]; rfl
      rw [ha1, ha2, ha3]
      show some ((arr.val[k - 1]).val, (arr.val[k]).val, (arr.val[k + 1]).val)
        = some ((cur.val[k - 1]).val, (cur.val[k]).val, (cur.val[k + 1]).val)
      have hg1 : (arr.val[k - 1]).val = (cur.val[k - 1]).val := by
        rw [List.getElem_of_eq hcur_arr]
      have hg2 : (arr.val[k]).val = (cur.val[k]).val := by
        rw [List.getElem_of_eq hcur_arr]
      have hg3 : (arr.val[k + 1]).val = (cur.val[k + 1]).val := by
        rw [List.getElem_of_eq hcur_arr]
      rw [hg1, hg2, hg3]
    have hne := h_no_ext k ((cur.val[k - 1]).val) ((cur.val[k]).val) ((cur.val[k + 1]).val) hmatch
    unfold NotStrictExtremum IsStrictMin IsStrictMax at hne
    rw [hc1, hc2, hc3]
    exact hne
  -- loop1 characterization
  have hloop1 : transform_array_loop1 (Slice.len arr) cur true = ok cur :=
    loop1_char (Slice.len arr) cur h_len_ge' h_len_le' (by rw [hcur_arr, hlen_eq])
      h_noext_cur
  -- assemble transform_array
  have htransform : transform_array arr = ok cur := by
    unfold transform_array
    dsimp only
    rw [hcur_eq]
    simp only [Std.pure_bind]
    rw [if_neg (by
      intro hlt
      have hval : arr.len.val < (3#usize : Std.Usize).val := hlt
      have h3 : (3#usize : Std.Usize).val = 3 := rfl
      rw [h3] at hval
      omega)]
    exact hloop1
  refine ⟨cur, htransform, ?_⟩
  -- resVals cur = arrVals arr
  unfold resVals arrVals
  rw [hcur_arr]

theorem spec_7_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100)
    (h_no_ext : ∀ (i : Nat) (l x r : Int),
      window? (arrVals arr) i = some (l, x, r) → NotStrictExtremum x l r), ∃ r : alloc.vec.Vec Std.I64, transform_array arr = ok r ∧ resVals r = arrVals arr) := by
  sorry

/-- r[0] = arr[0], r[2] = arr[2], and r[1] = min(arr[0], arr[2]) if arr[1] < min(arr[0], arr[2]); r[1] = max(arr[0], arr[2]) if arr[1] > max(arr[0], arr[2]); otherwise r[1] = arr[1].
  Preconditions: len(arr) = 3, and for every i with 0 <= i < 3, 1 <= arr[i] <= 100. -/
theorem spec_8 (arr : Slice Std.I64) (h_len : (arrVals arr).length = 3)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        resVals r =
          [ (arrVals arr).get ⟨0, by omega⟩
          , threePoint ((arrVals arr).get ⟨0, by omega⟩) ((arrVals arr).get ⟨1, by omega⟩)
              ((arrVals arr).get ⟨2, by omega⟩)
          , (arrVals arr).get ⟨2, by omega⟩ ] := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len : (arrVals arr).length = 3)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        resVals r =
          [ (arrVals arr).get ⟨0, by omega⟩
          , threePoint ((arrVals arr).get ⟨0, by omega⟩) ((arrVals arr).get ⟨1, by omega⟩)
              ((arrVals arr).get ⟨2, by omega⟩)
          , (arrVals arr).get ⟨2, by omega⟩ ]) := by
  sorry

/-- If s is any array of the same length as arr such that step(s) = s and there exists a non-negative integer k with s = step^k(arr) (where step is the day operation defined in spec_1), then s = r.
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_9 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100)
    (r : alloc.vec.Vec Std.I64) (hr : transform_array arr = ok r) (s : List Int)
    (hs_len : s.length = (arrVals arr).length) (hs_fix : step s = s)
    (hs_reach : ∃ k : Nat, (step^[k]) (arrVals arr) = s) :
    s = resVals r := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100)
    (r : alloc.vec.Vec Std.I64) (hr : transform_array arr = ok r) (s : List Int)
    (hs_len : s.length = (arrVals arr).length) (hs_fix : step s = s)
    (hs_reach : ∃ k : Nat, (step^[k]) (arrVals arr) = s), s = resVals r) := by
  sorry

/-- For every i with 0 < i < len(arr)-1, if arr[i] is not a strict local extremum in arr (i.e., it is not the case that (arr[i] < arr[i-1] and arr[i] < arr[i+1]) and not the case that (arr[i] > arr[i-1] and arr[i] > arr[i+1])), then r[i] = arr[i].
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_10 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        ∀ (i : Nat) (l x u : Int),
          window? (arrVals arr) i = some (l, x, u) → NotStrictExtremum x l u → (resVals r)[i]? = some x := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧
        ∀ (i : Nat) (l x u : Int),
          window? (arrVals arr) i = some (l, x, u) → NotStrictExtremum x l u → (resVals r)[i]? = some x) := by
  sorry

/-- len(r) = len(arr).
  Preconditions: len(arr) >= 3, len(arr) <= 100, and for every i with 0 <= i < len(arr), 1 <= arr[i] <= 100. -/
theorem spec_11 (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100) :
    ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧ (resVals r).length = (arrVals arr).length := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (arr : Slice Std.I64) (h_len_ge : 3 ≤ (arrVals arr).length)
    (h_len_le : (arrVals arr).length ≤ 100)
    (h_range : ∀ (i : Nat) (x : Int), (arrVals arr)[i]? = some x → 1 ≤ x ∧ x ≤ 100), ∃ r : alloc.vec.Vec Std.I64,
      transform_array arr = ok r ∧ (resVals r).length = (arrVals arr).length) := by
  sorry

end AegisSpec.TransformArray
