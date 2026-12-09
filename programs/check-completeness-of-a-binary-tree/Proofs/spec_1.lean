import Aegis.IsCompleteTree.Code.Funs

/-
Proof of `spec_1` (check-completeness-of-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsCompleteTree.is_complete_tree`

LeetCode problem `check-completeness-of-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsCompleteTree

  open Aegis.IsCompleteTree

  def nodeCount : Tree → Nat
    | .Null => 0
    | .Node _ l r => nodeCount l + nodeCount r + 1

  def valuesBounded : Tree → Prop
    | .Null => True
    | .Node v l r =>
        1 ≤ v.val ∧ v.val ≤ 1000 ∧ valuesBounded l ∧ valuesBounded r

  def ValidTree (t : Tree) : Prop :=
    1 ≤ nodeCount t ∧ nodeCount t ≤ 100 ∧ valuesBounded t

  def heapIndicesAux : Tree → Nat → List Nat
    | .Null, _ => []
    | .Node _ l r, i =>
        i :: (heapIndicesAux l (2 * i) ++ heapIndicesAux r (2 * i + 1))

  def heapIndices (t : Tree) : List Nat :=
    heapIndicesAux t 1

  def nodesAtDepth : Tree → Nat → List Tree
    | .Null, _ => []
    | .Node v l r, 0 => [.Node v l r]
    | .Node _ l r, d + 1 => nodesAtDepth l d ++ nodesAtDepth r d

  def slotsAtDepth : Tree → Nat → List Tree
    | .Null, 0 => [.Null]
    | .Null, _ + 1 => []
    | .Node v l r, 0 => [.Node v l r]
    | .Node _ l r, d + 1 => slotsAtDepth l d ++ slotsAtDepth r d

  def levels : Tree → Nat
    | .Null => 0
    | .Node _ l r => max (levels l) (levels r) + 1

  def height (t : Tree) : Nat := levels t - 1

  def bfsSlots (t : Tree) : List Tree :=
    (List.range (levels t + 1)).flatMap (slotsAtDepth t)

  def NoNodeAfterNull : List Tree → Prop
    | [] => True
    | .Null :: rest => ∀ s ∈ rest, s = .Null
    | .Node _ _ _ :: rest => NoNodeAfterNull rest

  def occupiedPositions : Tree → Nat → List Nat
    | .Null, _ => []
    | .Node _ _ _, 0 => [0]
    | .Node _ l r, d + 1 =>
        (occupiedPositions l d).map (fun p => 2 * p) ++
          (occupiedPositions r d).map (fun p => 2 * p + 1)

  def ShapeComplete (t : Tree) : Prop :=
    ∃ h : Nat,
      (∀ d : Nat, h < d → nodesAtDepth t d = []) ∧
      (∀ d : Nat, d < h → ∀ p : Nat, p < 2 ^ d → p ∈ occupiedPositions t d) ∧
      ∃ m : Nat,
        1 ≤ m ∧ m ≤ 2 ^ h ∧
          ∀ p : Nat, p ∈ occupiedPositions t h ↔ p < m

  def SameShape : Tree → Tree → Prop
    | .Null, .Null => True
    | .Node _ l r, .Node _ l' r' => SameShape l l' ∧ SameShape r r'
    | _, _ => False

  def HasLeftNullRightNode : Tree → Prop
    | .Null => False
    | .Node _ l r =>
        (l = .Null ∧ ∃ v l' r', r = .Node v l' r') ∨
          HasLeftNullRightNode l ∨ HasLeftNullRightNode r



  example : (1#i64 + 0#i64 : Result Std.I64) = Result.ok (1#i64) := by rfl
  example : ((1#i64 : Std.I64) + (0#i64 : Std.I64)) = Result.ok (1#i64) := by rfl

  -- Monadic nat→I64 matching the WASM arithmetic pattern
  def natToI64 : Nat → Result Std.I64
    | 0 => Result.ok 0#i64
    | n + 1 => do let x ← natToI64 n; 1#i64 + x

  theorem natToI64_succ (n : Nat) :
      natToI64 (n + 1)
        = (do let x ← natToI64 n; (1#i64 + x : Result Std.I64)) := rfl

-- bounds of any I64 value
theorem i64_val_bounds (v : Std.I64) :
    (-2 ^ (63 : ℕ) ≤ (v.val : ℤ) ∧ (v.val : ℤ) < 2 ^ (63 : ℕ)) := by
  have h1 : (-2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ (v.val : ℤ)) :=
    BitVec.le_toInt v.bv
  have h2 : ((v.val : ℤ) < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :=
    BitVec.toInt_lt
  exact ⟨h1, h2⟩

-- the coercion of an I64 value into ℤ matches the int representation
theorem i64_val_coe (v : Std.I64) : ((v.val : ℤ)) = v.val := rfl

-- ofIntCore respects equality of the underlying integer (proof-irrelevant bounds)
theorem ofIntCore_congr {x y : ℤ} (hxy : x = y)
    (hx : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (Std.IScalarTy.I64.numBits - 1))
    (hy : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ y ∧ y < 2 ^ (Std.IScalarTy.I64.numBits - 1)) :
    Aeneas.Std.IScalar.ofIntCore x hx = Aeneas.Std.IScalar.ofIntCore y hy := by
  subst hxy
  rfl

-- generic reduction of a scalar monadic add when the result fits in I64
theorem scalar_add_eq (a b : Std.I64) (r : Std.I64)
    (hr : r.val = a.val + b.val) (hb : -2 ^ (63 : ℕ) ≤ r.val ∧ r.val < 2 ^ (63 : ℕ)) :
    (a + b : Result Std.I64) = Result.ok r := by
  show Aeneas.Std.IScalar.add a b = Result.ok r
  unfold Aeneas.Std.IScalar.add Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  have hbound : Aeneas.Std.IScalar.check_bounds Std.IScalarTy.I64 (a.val + b.val) = true := by
    rw [← hr]
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hb
  rw [dif_pos hbound]
  show Result.ok (Aeneas.Std.IScalar.ofIntCore (a.val + b.val) _) = Result.ok r
  congr 1
  -- ofIntCore (a.val+b.val) h = r ; r = ofIntCore (r.val) (its own proof)
  have hrval : a.val + b.val = r.val := hr.symm
  have hbounds : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ r.val ∧ r.val < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    have := i64_val_bounds r
    have hnb : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [hnb]; exact this
  have hcmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 := rfl
  have hcmin : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -2^63 := rfl
  have hb2 : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (r.val : ℤ) ∧
      (r.val : ℤ) ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
    rw [hcmax, hcmin]
    refine ⟨hb.1, ?_⟩
    have := hb.2
    omega
  have hself : Aeneas.Std.IScalar.ofIntCore r.val hbounds = r :=
    Aeneas.Std.IScalar.ofInt_val r hb2
  exact (ofIntCore_congr hrval ?_ hbounds).trans hself

-- value of the I64 literal 1 as an integer
theorem one_val : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide

-- generic reduction of a scalar monadic multiply when the result fits in I64
theorem scalar_mul_eq (a b : Std.I64) (r : Std.I64)
    (hr : r.val = a.val * b.val) (hb : -2 ^ (63 : ℕ) ≤ r.val ∧ r.val < 2 ^ (63 : ℕ)) :
    (a * b : Result Std.I64) = Result.ok r := by
  show Aeneas.Std.IScalar.mul a b = Result.ok r
  unfold Aeneas.Std.IScalar.mul Aeneas.Std.IScalar.tryMk
  simp only [Aeneas.Std.IScalar.tryMkOpt]
  have hbound : Aeneas.Std.IScalar.check_bounds Std.IScalarTy.I64 ((a.val : ℤ) * b.val) = true := by
    rw [← hr]
    unfold Aeneas.Std.IScalar.check_bounds
    rw [decide_eq_true_eq]
    exact hb
  rw [dif_pos hbound]
  show Result.ok (Aeneas.Std.IScalar.ofIntCore ((a.val : ℤ) * b.val) _) = Result.ok r
  congr 1
  have hrval : (a.val : ℤ) * b.val = r.val := hr.symm
  have hbounds : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ r.val ∧ r.val < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    have := i64_val_bounds r
    have hnb : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
    rw [hnb]; exact this
  have hcmax : Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 = 2^63 - 1 := rfl
  have hcmin : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 = -2^63 := rfl
  have hb2 : Aeneas.Std.IScalar.cMin Std.IScalarTy.I64 ≤ (r.val : ℤ) ∧
      (r.val : ℤ) ≤ Aeneas.Std.IScalar.cMax Std.IScalarTy.I64 := by
    rw [hcmax, hcmin]
    refine ⟨hb.1, ?_⟩
    have := hb.2
    omega
  have hself : Aeneas.Std.IScalar.ofIntCore r.val hbounds = r :=
    Aeneas.Std.IScalar.ofInt_val r hb2
  exact (ofIntCore_congr hrval ?_ hbounds).trans hself

-- toInt of a BitVec 64 in terms of its toNat
theorem bitVec64_toInt_eq (x : BitVec 64) (k : Nat) (hx : x.toNat = k) :
    (2 * k < 2 ^ 64 → (x.toInt : ℤ) = k) ∧
      (¬ (2 * k < 2 ^ 64) → (x.toInt : ℤ) = k - 2 ^ 64) := by
  subst hx
  constructor
  · intro hcond
    rw [BitVec.toInt_eq_toNat_of_lt hcond]
  · intro hnotlt
    rw [BitVec.toInt, if_neg hnotlt]; push_cast; ring

-- every integer in the I64 range is realized by some I64 value
theorem exists_I64_val (n : ℤ) (h1 : -2 ^ (63 : ℕ) ≤ n) (h2 : n < 2 ^ (63 : ℕ)) :
    ∃ r : Std.I64, r.val = n := by
  have hnb : Std.IScalarTy.I64.numBits - 1 = 63 := rfl
  have hb : -2 ^ (Std.IScalarTy.I64.numBits - 1) ≤ n ∧ n < 2 ^ (Std.IScalarTy.I64.numBits - 1) := by
    rw [hnb]; exact ⟨h1, h2⟩
  refine ⟨Aeneas.Std.IScalar.ofIntCore n hb, ?_⟩
  -- ofIntCore n hb has val n
  unfold Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalar.val
  -- goal: (⟨(n % 2^64).toNat, _⟩ : BitVec 64).toInt = n
  have hnumBits : Std.IScalarTy.I64.numBits = 64 := rfl
  set k : Nat := (n % 2 ^ (64 : ℕ)).toNat with hk
  -- bounds on the integer remainder
  have hmod_nonneg : (0 : ℤ) ≤ n % 2 ^ (64 : ℕ) := by
    apply Int.emod_nonneg; positivity
  have hmod_lt : n % 2 ^ (64 : ℕ) < 2 ^ (64 : ℕ) := by
    apply Int.emod_lt_of_pos; positivity
  -- relate k to the remainder
  have hkn : (k : ℤ) = n % 2 ^ (64 : ℕ) := by
    rw [hk]; exact Int.toNat_of_nonneg hmod_nonneg
  -- the toNat of this BitVec is k
  have htoNat : (Aeneas.Std.IScalar.ofIntCore n hb).bv.toNat = k := rfl
  show (Aeneas.Std.IScalar.ofIntCore n hb).bv.toInt = n
  obtain ⟨hpos, hneg⟩ := bitVec64_toInt_eq _ k htoNat
  by_cases hsign : 0 ≤ n
  · -- nonnegative case: k = n, and 2*k < 2^64
    have hk_eq : (k : ℤ) = n := by
      rw [hkn]
      exact Int.emod_eq_of_lt hsign (by
        have : (2 : ℤ) ^ (63 : ℕ) ≤ 2 ^ (64 : ℕ) := by
          apply pow_le_pow_right₀ <;> norm_num
        omega)
    have hcond : 2 * k < 2 ^ (64 : ℕ) := by
      have hk_lt : (k : ℤ) < 2 ^ (63 : ℕ) := by rw [hk_eq]; exact h2
      have h2k : (2 * k : ℤ) < 2 ^ (64 : ℕ) := by
        have : (2 : ℤ) ^ (63 : ℕ) * 2 = 2 ^ (64 : ℕ) := by ring
        nlinarith [hk_lt]
      exact_mod_cast h2k
    rw [hpos hcond]; exact hk_eq
  · -- negative case
    push_neg at hsign
    have hk_eq : (k : ℤ) = n + 2 ^ (64 : ℕ) := by
      rw [hkn]
      have hmod : n % 2 ^ (64 : ℕ) = n + 2 ^ (64 : ℕ) := by
        have hed : n % 2 ^ (64 : ℕ) + (n / 2 ^ (64 : ℕ)) * 2 ^ (64 : ℕ) = n :=
          Int.emod_add_ediv_mul n (2 ^ (64 : ℕ))
        have hdiv : n / 2 ^ (64 : ℕ) = -1 := by
          apply Int.ediv_eq_neg_one_of_neg_of_le hsign
          have : (2 : ℤ) ^ (63 : ℕ) ≤ 2 ^ (64 : ℕ) := by
            apply pow_le_pow_right₀ <;> norm_num
          have h1' : -n ≤ 2 ^ (63 : ℕ) := by linarith [h1]
          exact_mod_cast (by push_cast; linarith [h1'] : (-n : ℤ) ≤ 2 ^ (64 : ℕ))
        rw [hdiv] at hed; linarith [hed]
      rw [hmod]
    have hnotlt : ¬ (2 * k < 2 ^ (64 : ℕ)) := by
      have hbig : (2 : ℤ) ^ 64 ≤ 2 * (k : ℤ) := by rw [hk_eq]; nlinarith [hsign]
      intro hcon
      have hcon' : (2 * k : ℤ) < 2 ^ (64 : ℕ) := by exact_mod_cast hcon
      nlinarith [hbig, hcon']
    rw [hneg hnotlt, hk_eq]
    push_cast
    ring

-- the value carried by natToI64 has integer value n, when n fits in I64
theorem natToI64_spec (n : Nat) (hn : n ≤ 2 ^ (63 : ℕ) - 1) :
    ∃ v : Std.I64, v.val = n ∧ natToI64 n = Result.ok v := by
  induction n with
  | zero => exact ⟨0#i64, by decide, rfl⟩
  | succ m ih =>
    have hm : m ≤ 2 ^ (63 : ℕ) - 1 := by omega
    obtain ⟨v, hv, he⟩ := ih hm
    have hrval : ((1#i64 : Std.I64).val + v.val) = ((m : ℤ) + 1) := by
      have h1 : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
      rw [h1, hv]; push_cast; ring
    have h2z : (1 : ℤ) ≤ 2 ^ (63 : ℕ) := by
      have : (0 : ℤ) < 2 ^ (63 : ℕ) := by positivity
      omega
    have hrbnd_lo : -2 ^ (63 : ℕ) ≤ ((m : ℤ) + 1) := by
      have : (0 : ℤ) ≤ (m : ℤ) := by positivity
      omega
    have hrbnd_hi : ((m : ℤ) + 1) < 2 ^ (63 : ℕ) := by
      have hcast : (m : ℤ) + 1 ≤ ((2 ^ (63 : ℕ) - 1 : Nat) : ℤ) := by exact_mod_cast hn
      have h2 : ((2 ^ (63 : ℕ) - 1 : Nat) : ℤ) = 2 ^ (63 : ℕ) - 1 := by
        have : (1 : ℕ) ≤ 2 ^ (63 : ℕ) := Nat.one_le_two_pow
        omega
      rw [h2] at hcast; omega
    obtain ⟨r, hr⟩ := exists_I64_val ((m : ℤ) + 1) hrbnd_lo hrbnd_hi
    refine ⟨r, ?_, ?_⟩
    · exact hr
    · rw [natToI64_succ, he]
      simp only [bind_ok]
      apply scalar_add_eq (1#i64) v r
      · rw [hr]; exact hrval.symm
      · rw [hr]; exact ⟨hrbnd_lo, hrbnd_hi⟩

-- count_nodes succeeds with a value equal to the node count
theorem count_nodes_spec (t : Tree) (hbound : nodeCount t ≤ 2 ^ (63 : ℕ) - 1) :
    ∃ v : Std.I64, v.val = (nodeCount t : ℤ) ∧ count_nodes t = Result.ok v := by
  cases t with
  | Null => exact ⟨0#i64, by simp [nodeCount], by simp [count_nodes]⟩
  | Node v l r =>
    have hbnd : nodeCount l + nodeCount r + 1 ≤ 2 ^ (63 : ℕ) - 1 := hbound
    obtain ⟨vl, hvl, hcl⟩ := count_nodes_spec l (by omega)
    obtain ⟨vr, hvr, hcr⟩ := count_nodes_spec r (by omega)
    have hvlbnd := i64_val_bounds vl
    have hvrbnd := i64_val_bounds vr
    have h1val : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
    -- target value w with integer value nodeCount l + nodeCount r + 1
    have hwlo : -2 ^ (63 : ℕ) ≤ ((nodeCount l : ℤ) + nodeCount r + 1) := by
      have : (0 : ℤ) ≤ (nodeCount l : ℤ) := by positivity
      have : (0 : ℤ) ≤ (nodeCount r : ℤ) := by positivity
      omega
    have hwhi : ((nodeCount l : ℤ) + nodeCount r + 1) < 2 ^ (63 : ℕ) := by
      have hl0 : (0 : ℤ) ≤ (nodeCount l : ℤ) := by positivity
      have hr0 : (0 : ℤ) ≤ (nodeCount r : ℤ) := by positivity
      have hcast : ((nodeCount l + nodeCount r + 1 : Nat) : ℤ) ≤ ((2 ^ (63 : ℕ) - 1 : Nat) : ℤ) := by
        exact_mod_cast hbound
      have h2 : ((2 ^ (63 : ℕ) - 1 : Nat) : ℤ) = 2 ^ (63 : ℕ) - 1 := by
        have : (1 : ℕ) ≤ 2 ^ (63 : ℕ) := Nat.one_le_two_pow
        omega
      rw [h2] at hcast
      push_cast at hcast
      omega
    obtain ⟨w, hw⟩ := exists_I64_val ((nodeCount l : ℤ) + nodeCount r + 1) hwlo hwhi
    refine ⟨w, hw, ?_⟩
    -- the integer value of w is the sum of the three contributions
    have hwval : w.val = (1#i64 : Std.I64).val + vl.val + vr.val := by
      rw [hw, hvl, hvr, h1val]; ring
    -- bounds on w
    have hwbnd : -2 ^ (63 : ℕ) ≤ w.val ∧ w.val < 2 ^ (63 : ℕ) := i64_val_bounds w
    -- value u = 1 + vl as an I64
    have hu_lo : -2 ^ (63 : ℕ) ≤ ((1#i64 : Std.I64).val + vl.val) := by
      have := i64_val_bounds (1#i64)
      have h1 : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
      rw [h1]; omega
    have hu_hi : ((1#i64 : Std.I64).val + vl.val) < 2 ^ (63 : ℕ) := by
      have := i64_val_bounds vl
      have h1 : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
      rw [h1]; omega
    obtain ⟨u, hu⟩ := exists_I64_val ((1#i64 : Std.I64).val + vl.val) hu_lo hu_hi
    -- 1#i64 + vl reduces to ok u
    have hadd1 : ((1#i64 : Std.I64) + vl : Result Std.I64) = Result.ok u := by
      apply scalar_add_eq (1#i64) vl u hu
      rw [hu]; exact ⟨hu_lo, hu_hi⟩
    -- reduce the monadic computation
    simp only [count_nodes, hcl, hcr, bind_ok]
    rw [hadd1]
    simp only [bind_ok]
    -- goal: (u + vr : Result Std.I64) = Result.ok w
    apply scalar_add_eq u vr w
    · show w.val = u.val + vr.val
      rw [hwval, hu]
    · exact hwbnd

  -- Characterization of check_complete: it returns ok true iff every heap index
  -- (rooted at the given Nat index) is at most total.
  theorem check_complete_spec (t : Tree) (idx total : Std.I64) (hidx : (1 : ℤ) ≤ idx.val)
      (htotal : total.val < 2 ^ (62 : ℕ)) :
      check_complete t idx total = Result.ok true ↔
        ∀ i ∈ heapIndicesAux t (idx.val.toNat : ℕ), i ≤ (total.val.toNat : ℕ) := by
    induction t generalizing idx with
    | Null =>
      simp only [check_complete, heapIndicesAux, List.mem_nil_iff]
      simp
    | Node v l r ihl ihr =>
      -- abbreviation for the Nat heap index of this node
      set j : ℕ := idx.val.toNat with hj
      -- recover the integer value of idx from j
      have hjval : (j : ℤ) = idx.val := Int.toNat_of_nonneg (by omega)
      have hj1 : 1 ≤ j := by rw [hj]; omega
      have hbig2pos : (0 : ℤ) < 2 ^ (63 : ℕ) := by positivity
      -- unfold the Node case
      rw [check_complete]
      by_cases hgt : idx > total
      · rw [if_pos hgt]
        constructor
        · intro h; exact absurd h (by simp)
        · intro hmem
          -- idx itself is in the list, so j ≤ total.val.toNat, contradicting idx > total
          have hmemidx : j ∈ heapIndicesAux (Tree.Node v l r) j := by
            simp [heapIndicesAux]
          have hmemj := hmem j hmemidx
          have hjt : (j : ℤ) ≤ (total.val.toNat : ℤ) := by exact_mod_cast hmemj
          have hgt' : (total.val : ℤ) < idx.val := by exact_mod_cast hgt
          have hcase : total.val.toNat = 0 ∨ (total.val.toNat : ℤ) = total.val := by
            rcases le_or_gt 0 total.val with h | h
            · right; exact Int.toNat_of_nonneg h
            · left; omega
          rcases hcase with h | h
          · rw [h] at hjt; push_cast at hjt; omega
          · rw [h] at hjt; omega
      · rw [if_neg hgt]
        -- idx.val ≤ total.val < 2^62, so child indices fit in I64
        have hle : idx.val ≤ total.val := by
          have : idx ≤ total := not_lt.mp hgt
          exact_mod_cast this
        have hjtotal : (j : ℤ) ≤ total.val := by rw [hjval]; omega
        have hjlt : (j : ℤ) < 2 ^ (62 : ℕ) := by
          have hbigpos : (0 : ℤ) < 2 ^ (62 : ℕ) := by positivity
          omega
        -- c2 : the I64 value of the left-child index 2*j
        have hidx2_lo : -2 ^ (63 : ℕ) ≤ ((2 * j : ℕ) : ℤ) := by
          have h0 : (0 : ℤ) ≤ ((2 * j : ℕ) : ℤ) := Nat.cast_nonneg _
          omega
        have hidx2_hi : ((2 * j : ℕ) : ℤ) < 2 ^ (63 : ℕ) := by
          have htt : 2 * (j : ℤ) < 2 ^ (63 : ℕ) := by nlinarith [hjlt]
          push_cast; omega
        obtain ⟨c2, hc2⟩ := exists_I64_val ((2 * j : ℕ) : ℤ) hidx2_lo hidx2_hi
        have hc2val : c2.val = ((2 * j : ℕ) : ℤ) := hc2
        have hmul : ((idx * 2#i64 : Result Std.I64)) = Result.ok c2 := by
          apply scalar_mul_eq idx (2#i64) c2
          · have h1 : ((2#i64 : Std.I64).val : ℤ) = 2 := by decide
            rw [hc2val, h1]; push_cast; rw [hjval]; ring
          · rw [hc2val]; exact ⟨hidx2_lo, hidx2_hi⟩
        -- c3 : the I64 value of the right-child index 2*j+1
        have hi1_lo : -2 ^ (63 : ℕ) ≤ ((c2.val + 1 : ℤ)) := by
          rw [hc2val]
          have h0 : (0 : ℤ) ≤ ((2 * j : ℕ) : ℤ) := Nat.cast_nonneg _
          omega
        have hi1_hi : ((c2.val + 1 : ℤ)) < 2 ^ (63 : ℕ) := by
          rw [hc2val]
          have htt : 2 * (j : ℤ) + 1 < 2 ^ (63 : ℕ) := by nlinarith [hjlt]
          push_cast; omega
        obtain ⟨c3, hc3⟩ := exists_I64_val (c2.val + 1) hi1_lo hi1_hi
        have hc3val : c3.val = c2.val + 1 := hc3
        have hadd : ((c2 + 1#i64 : Result Std.I64)) = Result.ok c3 := by
          apply scalar_add_eq c2 (1#i64) c3
          · rw [hc3val]; rfl
          · rw [hc3val]; exact ⟨hi1_lo, hi1_hi⟩
        -- the Nat indices of children
        have hc2j : c2.val.toNat = 2 * j := by rw [hc2val]; push_cast; omega
        have hc3j : c3.val.toNat = 2 * j + 1 := by rw [hc3val, hc2val]; push_cast; omega
        -- bounds for IH application
        have hc2_ge1 : (1 : ℤ) ≤ c2.val := by rw [hc2val]; push_cast; omega
        simp only [hmul, bind_ok]
        by_cases hleft : (check_complete l c2 total = Result.ok true)
        · simp only [hleft, bind_ok, hadd, if_true]
          -- apply IHs
          have hIHl := ihl c2 hc2_ge1
          have hIHr := ihr c3 (by rw [hc3val]; omega)
          -- j itself is ≤ total (since idx.val ≤ total.val)
          have hjtotal : j ≤ total.val.toNat := by
            have h0 : (0 : ℤ) ≤ idx.val := by omega
            have := Int.toNat_of_nonneg h0
            -- j = idx.val.toNat, total.val.toNat relation
            have hle' : idx.val ≤ total.val := hle
            have ht0 : (0 : ℤ) ≤ total.val := by omega
            omega
          -- LA subtree all ≤ total (since left check passed)
          have hLA_all : ∀ i ∈ heapIndicesAux l (c2.val.toNat), i ≤ total.val.toNat := by
            rw [← hIHl]; exact hleft
          rw [hIHr, hc3j]
          -- relate the index lists: Node's list is j :: (LA (2j) ++ LR (2j+1))
          constructor
          · intro h
            intro i hi
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hjtotal
            · rcases List.mem_append.mp hi with hi | hi
              · exact hLA_all i (by rwa [← hc2j] at hi)
              · exact h i hi
          · intro h
            intro i hi
            -- goal: ∀ i ∈ LR(2j+1), i ≤ total ; h : ∀ i ∈ j::(LA++LR), i ≤ total
            exact h i (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr hi))))
        · -- left check fails: LHS is false, and RHS is false too
          constructor
          · intro h
            -- the LHS reduces to something other than `ok true`, which is contradictory
            revert h
            generalize hcres : check_complete l c2 total = cr at hleft ⊢
            cases cr with
            | ret b =>
              rcases b with _ | _
              · -- cr = ok false → do-block reduces to ok false ≠ ok true
                intro h; simp at h
              · -- cr = ok true, contradicts hleft
                exact absurd rfl hleft
            | vis e =>
              -- cr = error → do-block reduces to error ≠ ok true
              intro h; simp at h
            | div =>
              -- cr = div error → do-block reduces to error ≠ ok true
              intro h; simp at h
          · intro hmem
            exfalso
            have hjt : (j : ℤ) ≤ (total.val.toNat : ℤ) := by
              have hmemidx : j ∈ heapIndicesAux (Tree.Node v l r) j := by simp [heapIndicesAux]
              exact_mod_cast hmem j hmemidx
            have hleft_all : ∀ i ∈ heapIndicesAux l (c2.val.toNat), i ≤ total.val.toNat := by
              intro i hi
              have hmem2 : i ∈ heapIndicesAux (Tree.Node v l r) j := by
                rw [show heapIndicesAux (Tree.Node v l r) j
                      = j :: (heapIndicesAux l (2 * j) ++ heapIndicesAux r (2 * j + 1)) from rfl]
                refine List.mem_cons.mpr (Or.inr ?_)
                exact List.mem_append.mpr (Or.inl (by rwa [hc2j] at hi))
              exact hmem i hmem2
            have hleft_ok : check_complete l c2 total = Result.ok true := by
              rw [ihl c2 hc2_ge1]
              exact hleft_all
            exact absurd hleft_ok hleft

  -- length of the heap-index list equals the node count
  theorem heapIndicesAux_length (t : Tree) (idx : Nat) :
      (heapIndicesAux t idx).length = nodeCount t := by
    cases t with
    | Null => simp [heapIndicesAux, nodeCount]
    | Node v l r =>
      simp only [heapIndicesAux, nodeCount, List.length_append, List.length_cons]
      rw [heapIndicesAux_length l (2 * idx), heapIndicesAux_length r (2 * idx + 1)]

  -- every heap index is at least 1, provided the root index is at least 1
  theorem heapIndicesAux_ge (t : Tree) (idx : Nat) (hidx : 1 ≤ idx) :
      ∀ i ∈ heapIndicesAux t idx, 1 ≤ i := by
    cases t with
    | Null => intro i hi; simp [heapIndicesAux] at hi
    | Node v l r =>
      intro i hi
      simp only [heapIndicesAux, List.mem_cons, List.mem_append] at hi
      rcases hi with rfl | (hi | hi)
      · exact hidx
      · exact heapIndicesAux_ge l (2 * idx) (by omega) i hi
      · exact heapIndicesAux_ge r (2 * idx + 1) (by omega) i hi

  -- every element of a subtree carries the root index as a lower bound
  theorem heapIndicesAux_ge_self (t : Tree) (idx : Nat) :
      ∀ i ∈ heapIndicesAux t idx, idx ≤ i := by
    cases t with
    | Null => intro i hi; simp [heapIndicesAux] at hi
    | Node v l r =>
      intro i hi
      simp only [heapIndicesAux, List.mem_cons, List.mem_append] at hi
      rcases hi with rfl | (hi | hi)
      · exact le_refl _
      · exact le_trans (by omega : idx ≤ 2 * idx)
          (heapIndicesAux_ge_self l (2 * idx) i hi)
      · exact le_trans (by omega : idx ≤ 2 * idx + 1)
          (heapIndicesAux_ge_self r (2 * idx + 1) i hi)

  -- interval-prefix predicate: m is a binary prefix of a
  def IsPrefixInterval (m a : Nat) : Prop := ∃ k : Nat, m * 2 ^ k ≤ a ∧ a < (m + 1) * 2 ^ k

  -- every element of a subtree carries the root index as an interval-prefix
  theorem isPrefixInterval_of_mem (t : Tree) (m a : Nat)
      (h : a ∈ heapIndicesAux t m) : IsPrefixInterval m a := by
    induction t generalizing m with
    | Null => simp [heapIndicesAux] at h
    | Node v l r ihl ihr =>
      simp only [heapIndicesAux, List.mem_cons, List.mem_append] at h
      rcases h with rfl | (h | h)
      · exact ⟨0, by norm_num⟩
      · -- a ∈ subtree of left child 2*m
        obtain ⟨k, hk1, hk2⟩ := ihl (2 * m) h
        have hp : (0:Nat) < 2 ^ k := pow_pos (by norm_num) k
        refine ⟨k + 1, ?_, ?_⟩
        · have he : m * 2 ^ (k + 1) = (2 * m) * 2 ^ k := by rw [pow_succ]; ring
          rw [he]; exact hk1
        · have he : (m + 1) * 2 ^ (k + 1) = (2 * m + 1 + 1) * 2 ^ k := by rw [pow_succ]; ring
          rw [he]
          have hle : (2 * m + 1) * 2 ^ k ≤ (2 * m + 1 + 1) * 2 ^ k :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      · -- a ∈ subtree of right child 2*m+1
        obtain ⟨k, hk1, hk2⟩ := ihr (2 * m + 1) h
        have hp : (0:Nat) < 2 ^ k := pow_pos (by norm_num) k
        refine ⟨k + 1, ?_, ?_⟩
        · have he : m * 2 ^ (k + 1) = (2 * m) * 2 ^ k := by rw [pow_succ]; ring
          rw [he]
          have hstep : (2 * m) * 2 ^ k ≤ (2 * m + 1) * 2 ^ k :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans hstep hk1
        · have he : (m + 1) * 2 ^ (k + 1) = (2 * m + 1 + 1) * 2 ^ k := by rw [pow_succ]; ring
          rw [he]; exact hk2

  -- consecutive roots give disjoint index sets
  theorem not_prefixInterval_both (idx a : Nat) (hidx : 1 ≤ idx) :
      ¬ (IsPrefixInterval (2 * idx) a ∧ IsPrefixInterval (2 * idx + 1) a) := by
    rintro ⟨⟨k, hk1, hk2⟩, ⟨j, hj1, hj2⟩⟩
    -- a ∈ [2idx·2^k, (2idx+1)·2^k) and a ∈ [(2idx+1)·2^j, (2idx+2)·2^j).
    -- With idx ≥ 1 these sibling intervals (possibly at different depths) are disjoint.
    rcases le_total k j with hkj | hkj
    · -- j ≥ k : second interval lies entirely above the first
      have h1 : (2 * idx + 1) * 2 ^ j ≥ (2 * idx + 1) * 2 ^ k := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by norm_num) hkj
      have h2 : (2 * idx + 1) * 2 ^ k > a := hk2
      have : (2 * idx + 1) * 2 ^ j > a := lt_of_lt_of_le h2 h1
      omega
    · -- k ≥ j
      rcases eq_or_lt_of_le hkj with hkj_eq | hkj_gt
      · -- k = j : adjacent intervals, a sits below and above (2idx+1)·2^k
        subst hkj_eq
        -- hk2 : a < (2idx+1)·2^k ; hj1 : (2idx+1)·2^k ≤ a
        exact absurd hj1 (by omega)
      · -- k > j : write k = j + d with d ≥ 1
        have hpow : (2 : Nat) ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← pow_add]; congr 1; omega
        set d := k - j with hd
        have hdpos : 1 ≤ d := by omega
        have h2j_pos : 0 < (2 : Nat) ^ j := pow_pos (by norm_num) j
        -- first interval scaled: 2idx·2^d · 2^j ≤ a
        have hA : (2 * idx) * 2 ^ d * 2 ^ j ≤ a := by
          have : (2 * idx) * 2 ^ d * 2 ^ j = (2 * idx) * (2 ^ j * 2 ^ d) := by ring
          rw [this]
          rw [hpow] at hk1; exact hk1
        -- combine with second upper bound a < (2idx+2)·2^j : cancel 2^j
        have hlt : (2 * idx) * 2 ^ d * 2 ^ j < (2 * idx + 2) * 2 ^ j := by
          calc (2 * idx) * 2 ^ d * 2 ^ j ≤ a := hA
            _ < (2 * idx + 1 + 1) * 2 ^ j := hj2
        have hkey : (2 * idx) * 2 ^ d < 2 * idx + 2 :=
          lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
        -- but idx ≥ 1, d ≥ 1 ⇒ (2idx)·2^d ≥ (2idx)·2 ≥ 4, contradiction
        have hge4 : (2 * idx) * 2 ≤ (2 * idx) * 2 ^ d := by
          apply Nat.mul_le_mul_left
          calc (2 : Nat) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hdpos
        have h4idx : (2 * idx) * 2 = 4 * idx := by ring
        rw [h4idx] at hge4
        omega

  -- the heap-index list is nodup (for any starting index ≥ 1)
  theorem heapIndicesAux_nodup (t : Tree) (idx : Nat) (hidx : 1 ≤ idx) :
      (heapIndicesAux t idx).Nodup := by
    induction t generalizing idx with
    | Null => simp [heapIndicesAux]
    | Node v l r ihl ihr =>
      -- re-establish the bound for the children indices
      have hidx2 : 1 ≤ 2 * idx := by omega
      have hidx3 : 1 ≤ 2 * idx + 1 := by omega
      simp only [heapIndicesAux]
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, ihl (2 * idx) hidx2, ihr (2 * idx + 1) hidx3, ?_⟩
      · -- idx ∉ LA(2idx) ++ LR(2idx+1): every element there is ≥ 2*idx ≥ 2 > idx
        intro hmem
        rcases List.mem_append.mp hmem with h | h
        · have h := heapIndicesAux_ge_self l (2 * idx) idx h
          omega
        · have h := heapIndicesAux_ge_self r (2 * idx + 1) idx h
          omega
      · -- disjointness of the two subtrees' index sets
        intro a ha b hb
        intro hab
        subst hab
        exact not_prefixInterval_both idx a (by omega)
          ⟨isPrefixInterval_of_mem l (2 * idx) a ha,
           isPrefixInterval_of_mem r (2 * idx + 1) a hb⟩

  -- check_complete terminates with a successful result whenever the total fits
  theorem check_complete_ok (t : Tree) (idx total : Std.I64)
      (hidx_pos : (1 : ℤ) ≤ idx.val)
      (htotal : total.val < 2 ^ (61 : ℕ)) :
      ∃ b : Bool, check_complete t idx total = Result.ok b := by
    induction t generalizing idx with
    | Null => exact ⟨true, by rw [check_complete]⟩
    | Node v l r ihl ihr =>
      rw [check_complete]
      by_cases hgt : idx > total
      · exact ⟨false, by rw [if_pos hgt]⟩
      · rw [if_neg hgt]
        -- the multiplication idx * 2 stays within I64 bounds
        have hidx_le : idx.val ≤ total.val := not_lt.mp hgt
        have hidx_lt : idx.val < 2 ^ (61 : ℕ) := lt_of_le_of_lt hidx_le htotal
        have hmul_lo : -2 ^ (63 : ℕ) ≤ (idx.val * 2) := by
          have : (0 : ℤ) ≤ idx.val := by omega
          omega
        have hmul_hi : (idx.val * 2) < 2 ^ (63 : ℕ) := by
          nlinarith [hidx_lt]
        obtain ⟨i, hi⟩ := exists_I64_val (idx.val * 2) hmul_lo hmul_hi
        have hmulval : (idx * 2#i64 : Result Std.I64) = Result.ok i := by
          apply scalar_mul_eq idx (2#i64) i
          · show (i.val : ℤ) = idx.val * (2#i64).val
            have h2 : ((2#i64 : Std.I64).val : ℤ) = 2 := by decide
            rw [h2, hi]
          · rw [hi]; exact ⟨hmul_lo, hmul_hi⟩
        rw [hmulval, bind_ok]
        -- left child computation
        have hi_pos : (1 : ℤ) ≤ i.val := by rw [hi]; omega
        obtain ⟨bl, hbl⟩ := ihl i hi_pos
        rw [hbl, bind_ok]
        by_cases hbl_true : bl = true
        · subst hbl_true
          rw [if_pos rfl]
          -- i + 1 stays within bounds
          have hi_lo : -2 ^ (63 : ℕ) ≤ (i.val + 1) := by
            have := i64_val_bounds i; omega
          have hi_hi : (i.val + 1) < 2 ^ (63 : ℕ) := by
            have hib := i64_val_bounds i
            have hpos : (0 : ℤ) < 2 ^ (63 : ℕ) := by positivity
            omega
          obtain ⟨i1, hi1⟩ := exists_I64_val (i.val + 1) hi_lo hi_hi
          have haddval : (i + 1#i64 : Result Std.I64) = Result.ok i1 := by
            apply scalar_add_eq i (1#i64) i1
            · show (i1.val : ℤ) = i.val + (1#i64).val
              have h1 : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
              rw [h1]; rw [hi1]
            · rw [hi1]; exact ⟨hi_lo, hi_hi⟩
          rw [haddval, bind_ok]
          have hi1_pos : (1 : ℤ) ≤ i1.val := by rw [hi1]; omega
          obtain ⟨br, hbr⟩ := ihr i1 hi1_pos
          exact ⟨br, by rw [hbr]⟩
        · have hbl_false : bl = false := by
            cases bl with
            | false => rfl
            | true => exact absurd rfl hbl_true
          rw [hbl_false, if_neg (by simp)]
          exact ⟨false, rfl⟩
  /-- The function returns a result r : Bool, and r = true if and only if root is a complete binary tree. Equivalently, assign heap indices by giving the root index 1, the left child of a node with index i index 2*i, and the right child index 2*i+1; let I(root) be the set of indices of all nodes. Then r = true iff I(root) = {1, 2, ..., n}.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_1 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔
            ∀ i : Nat, i ∈ heapIndices root ↔ 1 ≤ i ∧ i ≤ nodeCount root) := by
    -- the node count fits in I64
    have hbound : nodeCount root ≤ 2 ^ (63 : ℕ) - 1 := by
      have := hroot.2.1; omega
    obtain ⟨total, htotal_val, hcount⟩ := count_nodes_spec root hbound
    -- the total value equals the node count (as a Nat)
    have htotal_nat : total.val.toNat = nodeCount root := by
      have hnn : (0 : ℤ) ≤ (nodeCount root : ℤ) := Nat.cast_nonneg _
      have : (total.val : ℤ) = (nodeCount root : ℤ) := htotal_val
      omega
    -- the index literal 1 has value 1
    have hone : ((1#i64 : Std.I64).val.toNat : ℕ) = 1 := by
      have : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
      omega
    -- unfold is_complete_tree and reduce the bind
    have htree : is_complete_tree root = check_complete root 1#i64 total := by
      show (do let total ← count_nodes root; check_complete root 1#i64 total)
        = check_complete root 1#i64 total
      rw [hcount]; simp only [bind_ok]
    -- total fits the hypothesis of check_complete_spec
    have htotal_lt : total.val < 2 ^ (62 : ℕ) := by
      have hle : total.val = (nodeCount root : ℤ) := htotal_val
      have h100 : nodeCount root ≤ 100 := hroot.2.1
      have : (total.val : ℤ) ≤ 100 := by rw [hle]; exact_mod_cast h100
      have hpos : (0 : ℤ) < 2 ^ (62 : ℕ) := by positivity
      omega
    -- total fits the tighter hypothesis of check_complete_ok
    have htotal_lt61 : total.val < 2 ^ (61 : ℕ) := by
      have hle : total.val = (nodeCount root : ℤ) := htotal_val
      have h100 : nodeCount root ≤ 100 := hroot.2.1
      have : (total.val : ℤ) ≤ 100 := by rw [hle]; exact_mod_cast h100
      have hpos : (0 : ℤ) < 2 ^ (61 : ℕ) := by positivity
      omega
    -- the result of check_complete
    have hone_pos : (1 : ℤ) ≤ ((1#i64 : Std.I64).val) := by decide
    obtain ⟨b, hcc⟩ := check_complete_ok root 1#i64 total hone_pos htotal_lt61
    refine ⟨b, ?_, ?_⟩
    · rw [htree, hcc]
    · -- the iff
      set L : List Nat := heapIndicesAux root 1 with hL
      -- basic facts about L
      have hlen : L.length = nodeCount root := by rw [hL]; exact heapIndicesAux_length root 1
      have hnodup : L.Nodup := by rw [hL]; exact heapIndicesAux_nodup root 1 (by norm_num)
      have hge1 : ∀ i ∈ L, 1 ≤ i := by rw [hL]; exact heapIndicesAux_ge root 1 (by norm_num)
      -- check_complete_spec characterisation, with idx = 1, total
      have hspec : check_complete root 1#i64 total = Result.ok true ↔
          ∀ i ∈ L, i ≤ nodeCount root := by
        have h := check_complete_spec root 1#i64 total (by
          have : ((1#i64 : Std.I64).val : ℤ) = 1 := by decide
          rw [this]) htotal_lt
        -- the index (1#i64).val.toNat is 1, and total.val.toNat is nodeCount root
        have hidx : ((1#i64 : Std.I64).val.toNat : ℕ) = 1 := hone
        rw [hidx] at h
        rw [h, ← htotal_nat]
      -- relate b to the all-≤-n condition
      have hb_le : b = true ↔ ∀ i ∈ L, i ≤ nodeCount root := by
        constructor
        · intro hb i hi
          have : check_complete root 1#i64 total = Result.ok true := by rw [hcc, hb]
          exact (hspec.mp this) i hi
        · intro hall
          have htrue : check_complete root 1#i64 total = Result.ok true := hspec.mpr hall
          rw [hcc] at htrue
          exact (Result.ok.injEq.mp htrue)
      -- forward direction: b = true ⇒ membership iff
      rw [hb_le]
      constructor
      · -- b = true ⇒ full membership characterisation
        intro hall i
        -- L.toFinset = Finset.Icc 1 (nodeCount root)
        have hsub : L.toFinset ⊆ Finset.Icc 1 (nodeCount root) := by
          intro a ha
          rw [List.mem_toFinset] at ha
          rw [Finset.mem_Icc]
          exact ⟨hge1 a ha, hall a ha⟩
        have hcardL : (L.toFinset).card = nodeCount root := by
          rw [List.toFinset_card_of_nodup hnodup, hlen]
        have hcardIcc : (Finset.Icc 1 (nodeCount root)).card = nodeCount root := by
          rw [Nat.card_Icc]; omega
        have heq : L.toFinset = Finset.Icc 1 (nodeCount root) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcardIcc, hcardL])
        constructor
        · intro hi
          have : i ∈ L.toFinset := by rw [List.mem_toFinset]; exact hi
          rw [heq, Finset.mem_Icc] at this
          exact this
        · intro hi
          have : i ∈ Finset.Icc 1 (nodeCount root) := by rw [Finset.mem_Icc]; exact hi
          rw [← heq, List.mem_toFinset] at this
          exact this
      · -- membership characterisation ⇒ b = true
        intro hchar
        intro i hi
        exact (hchar i).mp hi |>.2

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔
              ∀ i : Nat, i ∈ heapIndices root ↔ 1 ≤ i ∧ i ≤ nodeCount root)) := by
    sorry

  /-- For every such root, is_complete_tree(root) returns a result (an Ok Bool); it does not panic, overflow, or otherwise fail.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_2 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool, is_complete_tree root = Result.ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool, is_complete_tree root = Result.ok r) := by
    sorry

  /-- The function returns r : Bool, and r = true if and only if there exists an integer h >= 0 such that: (i) no node has depth greater than h; (ii) for every depth d with 0 <= d < h, all 2^d positions at depth d are occupied (positions at a depth are numbered left-to-right starting at 0); and (iii) at depth h the occupied positions are exactly 0, 1, ..., m-1 for some integer m with 1 <= m <= 2^h.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_3 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔ ShapeComplete root) := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔ ShapeComplete root)) := by
    sorry

  /-- The function returns r : Bool, and r = true if and only if the following holds in the breadth-first listing of node slots. Start with the root. Whenever a Node is listed, append its left child slot and right child slot at the end of the listing (each slot is either a Node or Null). Whenever a Null slot is listed, append nothing. Then no Node slot occurs after the first Null slot in this listing.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_4 (root : Tree) (hroot : ValidTree root) :
      ∃ r : Bool,
        is_complete_tree root = Result.ok r ∧
          (r = true ↔ NoNodeAfterNull (bfsSlots root)) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), ∃ r : Bool,
          is_complete_tree root = Result.ok r ∧
            (r = true ↔ NoNodeAfterNull (bfsSlots root))) := by
    sorry

  /-- The function returns r : Bool, and r = false.
    Preconditions: root is a finite Tree satisfying the problem constraints: it has n nodes with 1 <= n <= 100 and all node values in [1,1000]. Additionally, root contains at least one node x whose left child is Null and whose right child is a Node. -/
  theorem spec_5 (root : Tree) (hroot : ValidTree root)
      (hbad : HasLeftNullRightNode root) :
      ∃ r : Bool, is_complete_tree root = Result.ok r ∧ r = false := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root)
        (hbad : HasLeftNullRightNode root), ∃ r : Bool, is_complete_tree root = Result.ok r ∧ r = false) := by
    sorry

  /-- Let r = is_complete_tree(root) and r2 = is_complete_tree(root2). Both calls return results, and r = r2.
    Preconditions: root and root2 are finite Trees that have the same shape and both satisfy the problem constraints: each has n nodes with 1 <= n <= 100 and all node values in [1,1000]. Here same shape means root2 is obtained from root by replacing each node value by some value in [1,1000] while keeping the Null/Node structure and the left/right child positions unchanged. -/
  theorem spec_6 (root root2 : Tree) (hroot : ValidTree root)
      (hroot2 : ValidTree root2) (hsame : SameShape root root2) :
      ∃ r r2 : Bool,
        is_complete_tree root = Result.ok r ∧
          is_complete_tree root2 = Result.ok r2 ∧ r = r2 := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root root2 : Tree) (hroot : ValidTree root)
        (hroot2 : ValidTree root2) (hsame : SameShape root root2), ∃ r r2 : Bool,
          is_complete_tree root = Result.ok r ∧
            is_complete_tree root2 = Result.ok r2 ∧ r = r2) := by
    sorry

  /-- Whenever is_complete_tree(root) returns r = true, every node of root has a heap index i (root index 1, left child of index i has index 2*i, right child has index 2*i+1) satisfying 1 <= i <= n. Equivalently, no node has heap index greater than n.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_7 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok true →
        ∀ i : Nat, i ∈ heapIndices root → 1 ≤ i ∧ i ≤ nodeCount root := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok true →
          ∀ i : Nat, i ∈ heapIndices root → 1 ≤ i ∧ i ≤ nodeCount root) := by
    sorry

  /-- Whenever is_complete_tree(root) returns r = false, there exist heap indices j and k (defined by root index 1, left child 2*i, right child 2*i+1) such that 1 <= j < k, j is not the index of any node of root, and k is the index of some node of root.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_8 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok false →
        ∃ j k : Nat,
          1 ≤ j ∧ j < k ∧ j ∉ heapIndices root ∧ k ∈ heapIndices root := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok false →
          ∃ j k : Nat,
            1 ≤ j ∧ j < k ∧ j ∉ heapIndices root ∧ k ∈ heapIndices root) := by
    sorry

  /-- Whenever is_complete_tree(root) returns r = true, let h be the maximum depth of a node in root (the root has depth 0). Then h = floor(log2(n)), where n is the number of nodes. For every depth d with 0 <= d < h, the number of nodes at depth d is exactly 2^d. The number of nodes at depth h is n - (2^h - 1), and it satisfies 1 <= n - (2^h - 1) <= 2^h.
    Preconditions: root is a finite Tree built from Null and Node(v, left, right). Let n be the number of Node constructors in root. The problem constraints hold: 1 <= n <= 100, and every node value v satisfies 1 <= v <= 1000. -/
  theorem spec_9 (root : Tree) (hroot : ValidTree root) :
      is_complete_tree root = Result.ok true →
        let n := nodeCount root
        let h := height root
        h = Nat.log2 n ∧
          (∀ d : Nat, d < h → (nodesAtDepth root d).length = 2 ^ d) ∧
          (nodesAtDepth root h).length = n - (2 ^ h - 1) ∧
          1 ≤ n - (2 ^ h - 1) ∧ n - (2 ^ h - 1) ≤ 2 ^ h := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (hroot : ValidTree root), is_complete_tree root = Result.ok true →
          let n := nodeCount root
          let h := height root
          h = Nat.log2 n ∧
            (∀ d : Nat, d < h → (nodesAtDepth root d).length = 2 ^ d) ∧
            (nodesAtDepth root h).length = n - (2 ^ h - 1) ∧
            1 ≤ n - (2 ^ h - 1) ∧ n - (2 ^ h - 1) ≤ 2 ^ h) := by
    sorry

  end AegisSpec.IsCompleteTree
