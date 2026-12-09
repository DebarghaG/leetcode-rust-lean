import Aegis.BstToGst.Code.Funs

/-
Proof of `spec_1` (binary-search-tree-to-greater-sum-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BstToGst.bst_to_gst`

LeetCode problem `binary-search-tree-to-greater-sum-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BstToGst

open Aegis.BstToGst

inductive Move where

  | left : Move

  | right : Move
  deriving DecidableEq, Repr

def getAt : Tree → List Move → Tree
  | t, [] => t
  | Tree.Null, _ :: _ => Tree.Null
  | Tree.Node _ l _, Move.left :: p => getAt l p
  | Tree.Node _ _ r, Move.right :: p => getAt r p

def keyAt (t : Tree) (p : List Move) : Option Int :=
  match getAt t p with
  | Tree.Null => none
  | Tree.Node v _ _ => some v.val

def nodeKeys : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => nodeKeys l ++ v.val :: nodeKeys r

end AegisSpec.BstToGst

section -- inlined from Aegis.BstToGst.Code.GstHelpers

namespace Aegis.BstToGst

open Aeneas Aeneas.Std Result

/-- Mirror of `build` as a plain structural recursion producing a tree and
the final accumulator, using the same monadic operations. -/
def gstPair : Tree → Std.I64 → Result (Tree × Std.I64)
  | Tree.Null, acc => ok (Tree.Null, acc)
  | Tree.Node v left right, acc => do
    let (nr, acc1) ← gstPair right acc
    let acc2 ← acc1 + v
    let (nl, acc3) ← gstPair left acc2
    ok (Tree.Node acc2 nl nr, acc3)

theorem build_eq (t : Tree) (acc : Std.I64) :
    build t acc = gstPair t acc := by
  induction t generalizing acc with
  | Null => simp [build, gstPair]
  | Node v left right ihLeft ihRight =>
    rw [build.eq_2, gstPair.eq_2]
    simp only [ihRight, ihLeft]

/-! ### Value-level (Int) characterization -/

/-- Sum of all keys of a tree as an integer. -/
def treeSumInt : Tree → Int
  | Tree.Null => 0
  | Tree.Node v left right => treeSumInt left + v.val + treeSumInt right

/-- Encode an integer in `[0, 2^63)` as an `Std.I64`. -/
def intToI64 (x : Int) : Std.I64 :=
  if h : -(2:ℤ)^(64-1) ≤ x ∧ x < 2^(64-1) then Std.IScalar.ofIntCore x h
  else ⟨0, by norm_num⟩

theorem intToI64_val {x : Int} (hpos : 0 ≤ x) (hhi : x < 2^63) :
    (intToI64 x).val = x := by
  have hlo : -(2:ℤ)^(64-1) ≤ x := by norm_num; omega
  unfold intToI64
  rw [dif_pos ⟨hlo, hhi⟩]
  unfold Std.IScalar.val Std.IScalar.ofIntCore
  have key : BitVec.toInt ((⟨(x % 2^64).toNat,
        (by norm_num; omega : (x % 2^64).toNat < 2^64)⟩ : BitVec 64)) = x := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat]; omega)]
    show ((x % 2^64).toNat : ℤ) = x
    rw [Int.emod_eq_of_lt hpos (by norm_num; omega), Int.toNat_of_nonneg hpos]
  exact key

/-- The result tree with Int-valued accumulator. -/
def gstTree : Tree → Int → Tree
  | Tree.Null, _ => Tree.Null
  | Tree.Node v left right, acc =>
    Tree.Node (intToI64 (acc + treeSumInt right + v.val))
      (gstTree left (acc + treeSumInt right + v.val)) (gstTree right acc)

/-- The final accumulator value as an integer. -/
def gstAccInt (t : Tree) (acc : Int) : Int := acc + treeSumInt t

theorem intCast_val_eq {x : ℤ} (hpos : 0 ≤ x) (hhi : x < 2^63) :
    ((⟨x⟩ : Std.I64)).val = x := by
  show ((Int.cast x : BitVec 64)).toInt = x
  rw [BitVec.toInt_intCast, Int.bmod_def]
  have h1 : x % ((2^64 : ℕ) : ℤ) = x := by
    rw [show ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 from by norm_num]
    exact Int.emod_eq_of_lt hpos (by omega)
  rw [h1]
  have h2 : ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 := by norm_num
  rw [h2]
  split <;> omega

theorem ofIntCore_eq {x : ℤ} (hpos : 0 ≤ x) (hhi : x < 2^63) :
    ∀ (h : -(2:ℤ)^(64-1) ≤ x ∧ x < 2^(64-1)),
      Std.IScalar.ofIntCore x h = (⟨x⟩ : Std.I64) := by
  intro h
  apply IScalar.val_eq_imp
  show ((Std.IScalar.ofIntCore x h : Std.I64)).val = ((⟨x⟩ : Std.I64)).val
  rw [intCast_val_eq hpos hhi]
  show BitVec.toInt (BitVec.ofFin (w := 64) (Fin.mk ((x % 2^64).toNat) _)) = x
  rw [BitVec.toInt_eq_toNat_of_lt (by
    show 2 * ((x % 2^64).toNat) < 2^64
    have hlt : x < (2:ℤ)^64 := by
      have : (2:ℤ)^63 ≤ 2^64 := by norm_num
      omega
    have hx : x % (2:ℤ)^64 = x := Int.emod_eq_of_lt hpos (by omega)
    omega)]
  show ((x % 2^64).toNat : ℤ) = x
  have hx : x % (2:ℤ)^64 = x := Int.emod_eq_of_lt hpos (by omega)
  rw [hx, Int.toNat_of_nonneg hpos]

theorem intCast64_val {z : ℤ} (hpos : 0 ≤ z) (hhi : z < 2^63) :
    ((Int.cast z : BitVec 64)).toInt = z := by
  rw [BitVec.toInt_intCast, Int.bmod_def]
  have h1 : z % ((2^64 : ℕ) : ℤ) = z := by
    rw [show ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 from by norm_num]
    exact Int.emod_eq_of_lt hpos (by omega)
  rw [h1]
  have h2 : ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 := by norm_num
  rw [h2]
  split <;> omega

/-- The value of `⟨a.val + b.val⟩` (which adds the two casts in `BitVec`) equals
`a.val + b.val` when the sum is in range. -/
theorem cast_add_val {a b : Std.I64} (hapos : 0 ≤ a.val) (hbpos : 0 ≤ b.val)
    (hpos : 0 ≤ a.val + b.val) (hhi : a.val + b.val < 2^63) :
    ((⟨a.val + b.val⟩ : Std.I64)).val = a.val + b.val := by
  show ((Int.cast a.val : BitVec 64) + (Int.cast b.val : BitVec 64)).toInt = a.val + b.val
  rw [BitVec.toInt_add]
  rw [show (Int.cast a.val : BitVec 64).toInt = a.val from intCast64_val hapos (by omega)]
  rw [show (Int.cast b.val : BitVec 64).toInt = b.val from intCast64_val hbpos (by omega)]
  -- goal: (a.val + b.val).bmod 2^64 = a.val + b.val
  rw [Int.bmod_def]
  have h1 : (a.val + b.val) % ((2^64 : ℕ) : ℤ) = a.val + b.val := by
    rw [show ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 from by norm_num]
    exact Int.emod_eq_of_lt hpos (by omega)
  rw [h1]
  have h2 : ((2^64 : ℕ) : ℤ) = (2:ℤ)^64 := by norm_num
  rw [h2]
  split <;> omega

/-- Monadic addition value, valid when the sum is nonneg and below the I64 max. -/
theorem add_eq_ok {a b : Std.I64} (hapos : 0 ≤ a.val) (hbpos : 0 ≤ b.val)
    (hpos : 0 ≤ a.val + b.val) (hhi : a.val + b.val < 2^63) :
    (a + b : Result Std.I64) = ok ⟨a.val + b.val⟩ := by
  have hb : Std.IScalar.check_bounds Std.IScalarTy.I64 (a.val + b.val) = true := by
    unfold Std.IScalar.check_bounds
    have : -(2:ℤ)^(64-1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64-1) := by
      constructor <;> · norm_num; omega
    simpa using this
  have hbounds : -(2:ℤ)^(Std.IScalarTy.I64.numBits-1) ≤ a.val + b.val ∧
      a.val + b.val < 2^(Std.IScalarTy.I64.numBits-1) := by
    show -(2:ℤ)^(64-1) ≤ a.val + b.val ∧ a.val + b.val < 2^(64-1)
    constructor <;> · norm_num; omega
  -- the result I64 element produced by the monadic addition
  set c : Std.I64 := ⟨a.val + b.val⟩ with hc
  have hcval : c.val = a.val + b.val := by rw [hc]; exact cast_add_val hapos hbpos hpos hhi
  have hofc : Std.IScalar.ofIntCore (a.val + b.val)
      (⟨hbounds.1, hbounds.2⟩) = c := by
    apply IScalar.val_eq_imp
    rw [hcval]
    show (Std.IScalar.ofIntCore (a.val + b.val) _ : Std.I64).val = a.val + b.val
    unfold Std.IScalar.val Std.IScalar.ofIntCore
    show BitVec.toInt (BitVec.ofFin (w := 64) (Fin.mk (((a.val + b.val) % 2^64).toNat) _))
      = a.val + b.val
    have hlt : a.val + b.val < (2:ℤ)^64 := by
      have : (2:ℤ)^63 ≤ 2^64 := by norm_num
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (by
      show 2 * (((a.val + b.val) % 2^64).toNat) < 2^64
      have hx : (a.val + b.val) % (2:ℤ)^64 = a.val + b.val :=
        Int.emod_eq_of_lt hpos (by omega)
      omega)]
    show (((a.val + b.val) % 2^64).toNat : ℤ) = a.val + b.val
    have hx : (a.val + b.val) % (2:ℤ)^64 = a.val + b.val :=
      Int.emod_eq_of_lt hpos (by omega)
    rw [hx, Int.toNat_of_nonneg hpos]
  have hopt : Std.IScalar.tryMkOpt Std.IScalarTy.I64 (a.val + b.val) = some c := by
    rw [show Std.IScalar.tryMkOpt Std.IScalarTy.I64 (a.val + b.val)
        = if Std.IScalar.check_bounds Std.IScalarTy.I64 (a.val + b.val) = true
          then some (Std.IScalar.ofIntCore (a.val + b.val) ⟨hbounds.1, hbounds.2⟩)
          else none from rfl,
      if_pos hb, hofc]
  show (ofOption (Std.IScalar.tryMkOpt Std.IScalarTy.I64 (a.val + b.val))
      Error.integerOverflow) = ok c
  rw [hopt]
  rfl

/-! ### Structural and key-formula lemmas -/

/-- List of keys of a tree (mirror of `nodeKeys`). -/
def keysOf : Tree → List Int
  | Tree.Null => []
  | Tree.Node v l r => keysOf l ++ v.val :: keysOf r

/-- `treeSumInt` is the sum of the keys listed by `keysOf`. -/
theorem treeSumInt_eq_sum (t : Tree) :
    treeSumInt t = (keysOf t).sum := by
  induction t with
  | Null => simp [treeSumInt, keysOf]
  | Node v left right ihLeft ihRight =>
    simp only [treeSumInt, keysOf, List.sum_append, List.sum_cons]
    rw [ihLeft, ihRight]; ring

/-- Mirror of `IsBST` on `keysOf`. -/
def IsBST' : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ keysOf l, w < v.val) ∧ (∀ w ∈ keysOf r, v.val < w) ∧ IsBST' l ∧ IsBST' r

/-- All keys lie in `[0,100]`. -/
def KeysIn : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => (0 ≤ v.val ∧ v.val ≤ 100) ∧ KeysIn l ∧ KeysIn r

theorem keysOf_mem_left {v : Std.I64} {l r : Tree} {w : Int}
    (h : w ∈ keysOf l) : w ∈ keysOf (Tree.Node v l r) := by
  simp only [keysOf, List.mem_append, List.mem_cons]; exact Or.inl h

theorem keysOf_mem_right {v : Std.I64} {l r : Tree} {w : Int}
    (h : w ∈ keysOf r) : w ∈ keysOf (Tree.Node v l r) := by
  simp only [keysOf, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr h)

theorem keysOf_mem_node {v : Std.I64} {l r : Tree} :
    v.val ∈ keysOf (Tree.Node v l r) := by
  simp only [keysOf, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl trivial)

theorem keysOf_nonneg : ∀ {t : Tree} (hrange : KeysIn t) {x : Int},
    x ∈ keysOf t → 0 ≤ x := by
  intro t
  induction t with
  | Null => intro hrange x hx; simp [keysOf] at hx
  | Node v left right ihLeft ihRight =>
    intro hrange x hx
    simp only [keysOf, List.mem_append, List.mem_cons] at hx
    rcases hx with h | h | h
    · exact ihLeft hrange.2.1 h
    · rw [h]; exact hrange.1.1
    · exact ihRight hrange.2.2 h

/-- Under `KeysIn`, every key is nonnegative, hence so is the tree sum. -/
theorem treeSumInt_nonneg {t : Tree} (hrange : KeysIn t) : 0 ≤ treeSumInt t := by
  rw [treeSumInt_eq_sum]
  apply List.sum_nonneg
  intro x hx
  exact keysOf_nonneg hrange hx

/-- Each key in a `KeysIn` tree is at most 100. -/
theorem keysOf_le_hundred {t : Tree} (hrange : KeysIn t) {x : Int}
    (hx : x ∈ keysOf t) : x ≤ 100 := by
  induction t with
  | Null => simp only [keysOf, List.not_mem_nil] at hx
  | Node v left right ihLeft ihRight =>
    simp only [keysOf, List.mem_append, List.mem_cons] at hx
    rcases hx with h | h | h
    · exact ihLeft hrange.2.1 h
    · rw [h]; exact hrange.1.2
    · exact ihRight hrange.2.2 h

/-- Every key nonnegative and at most 100, so the sum is bounded by `100 * length`. -/
theorem treeSumInt_le {t : Tree} (hrange : KeysIn t) :
    treeSumInt t ≤ 100 * (keysOf t).length := by
  induction t with
  | Null => simp [treeSumInt, keysOf]
  | Node v left right ihLeft ihRight =>
    have hbv : v.val ≤ 100 := hrange.1.2
    have hsl : 0 ≤ treeSumInt left := treeSumInt_nonneg hrange.2.1
    have hsr : 0 ≤ treeSumInt right := treeSumInt_nonneg hrange.2.2
    have he : treeSumInt (Tree.Node v left right)
        = treeSumInt left + v.val + treeSumInt right := rfl
    have hl : treeSumInt left ≤ 100 * (keysOf left).length := ihLeft hrange.2.1
    have hr : treeSumInt right ≤ 100 * (keysOf right).length := ihRight hrange.2.2
    simp only [treeSumInt, keysOf, List.length_append, List.length_cons]
    ring_nf; ring_nf at hl hr; omega

/-- The monadic value of `build`: it produces the result tree `gstTree t acc.val`
and some final accumulator whose integer value is `acc.val + treeSumInt t`,
provided all values stay in range. -/
theorem build_val (t : Tree) (hrange : KeysIn t) :
    ∀ (acc : Std.I64), 0 ≤ acc.val → acc.val + treeSumInt t < 2^63 →
      ∃ accOut : Std.I64,
        build t acc = ok (gstTree t acc.val, accOut) ∧ accOut.val = acc.val + treeSumInt t := by
  induction t with
  | Null =>
    intro acc hacc hhi
    refine ⟨acc, ?_, ?_⟩
    · show build Tree.Null acc = ok (Tree.Null, acc)
      simp [build]
    · simp only [treeSumInt]; ring
  | Node v left right ihLeft ihRight =>
    intro acc hacc hhi
    have hvlo : 0 ≤ v.val ∧ v.val ≤ 100 := hrange.1
    have hrangeLeft : KeysIn left := hrange.2.1
    have hrangeRight : KeysIn right := hrange.2.2
    have hsr_nonneg : 0 ≤ treeSumInt right := treeSumInt_nonneg hrangeRight
    have hsl_nonneg : 0 ≤ treeSumInt left := treeSumInt_nonneg hrangeLeft
    have he : treeSumInt (Tree.Node v left right)
        = treeSumInt left + v.val + treeSumInt right := rfl
    rw [he] at hhi
    -- recursive call on right subtree (accumulator unchanged)
    obtain ⟨ar, hreq, har⟩ := ihRight hrangeRight acc hacc (by omega)
    -- value stored at this node
    set storeVal : Int := acc.val + treeSumInt right + v.val with hstore
    have hstore_nonneg : 0 ≤ storeVal := by omega
    have hhi' : acc.val + (treeSumInt left + v.val + treeSumInt right) < 2^63 := by omega
    have hstore_hi : storeVal < 2^63 := by
      simp only [hstore]; omega
    -- the right-accumulator as an I64 from Int
    set arI : Std.I64 := intToI64 (acc.val + treeSumInt right) with harI
    have harI_val : arI.val = acc.val + treeSumInt right :=
      intToI64_val (by omega) (by omega)
    -- monadic add (acc from right) + v reduces to ok (intToI64 storeVal)
    have hadd : ((arI : Std.I64) + v : Result Std.I64)
        = ok (intToI64 storeVal) := by
      have heq := add_eq_ok (a := arI) (b := v) (by rw [harI_val]; omega)
        hvlo.1 (by rw [harI_val]; omega) (by rw [harI_val]; omega)
      rw [heq]
      congr 1
      apply IScalar.val_eq_imp
      rw [cast_add_val (a := arI) (b := v) (by rw [harI_val]; omega) (by omega)
        (by rw [harI_val]; omega) (by rw [harI_val]; omega),
        harI_val, intToI64_val hstore_nonneg hstore_hi, hstore]
    -- recursive call on left subtree with accumulator = intToI64 storeVal
    obtain ⟨al, hleq, hal⟩ := ihLeft hrangeLeft (intToI64 storeVal)
      (by rw [intToI64_val hstore_nonneg hstore_hi]; exact hstore_nonneg)
      (by rw [intToI64_val hstore_nonneg hstore_hi]; simp only [treeSumInt, hstore]; omega)
    -- build one step
    have har_eq : ar = arI := by
      apply IScalar.val_eq_imp; rw [har, harI_val]
    have hb : build (Tree.Node v left right) acc
        = ok (Tree.Node (intToI64 storeVal)
            (gstTree left storeVal) (gstTree right acc.val), al) := by
      have hleq' : build left (intToI64 storeVal)
          = ok (gstTree left storeVal, al) := by
        rw [hleq]; congr 1
        rw [intToI64_val hstore_nonneg hstore_hi]
      rw [build.eq_2, hreq, har_eq]
      simp only [bind_ok]
      show ((((arI + v : Result Std.I64)) >>= fun acc2 =>
        ((build left acc2) >>= fun (new_left, acc3) =>
          ok (Tree.Node acc2 new_left (gstTree right acc.val), acc3)))) =
        ok (Tree.Node (intToI64 storeVal)
            (gstTree left storeVal) (gstTree right acc.val), al)
      rw [hadd]
      simp only [bind_tc_ok, hleq']
    refine ⟨al, hb, ?_⟩
    rw [hal, intToI64_val hstore_nonneg hstore_hi]
    simp only [treeSumInt, hstore]; ring

/-- `bst_to_gst` produces the result tree `gstTree root 0`. -/
theorem bst_to_gst_eq (root : Tree) (hrange : KeysIn root)
    (hhi : treeSumInt root < 2^63) :
    bst_to_gst root = ok (gstTree root (0#i64)) := by
  have hlo : (0#i64).val = 0 := by simp [Std.I64]
  have hhi' : (0#i64).val + treeSumInt root < 2^63 := by rw [hlo]; omega
  obtain ⟨accOut, hreq, _⟩ := build_val root hrange (0#i64) (by rw [hlo]) hhi'
  show (do let (t, _) ← build root (0#i64); ok t) = _
  rw [hreq, bind_tc_ok]

end Aegis.BstToGst

end -- Aegis.BstToGst.Code.GstHelpers

namespace AegisSpec.BstToGst
open Aegis.BstToGst

theorem getAt_node_left (v : Std.I64) (l r : Tree) (q : List Move) :
    getAt (Tree.Node v l r) (Move.left :: q) = getAt l q := rfl

theorem getAt_node_right (v : Std.I64) (l r : Tree) (q : List Move) :
    getAt (Tree.Node v l r) (Move.right :: q) = getAt r q := rfl

theorem keyAt_node_left (v : Std.I64) (l r : Tree) (q : List Move) :
    keyAt (Tree.Node v l r) (Move.left :: q) = keyAt l q := rfl

theorem keyAt_node_right (v : Std.I64) (l r : Tree) (q : List Move) :
    keyAt (Tree.Node v l r) (Move.right :: q) = keyAt r q := rfl

theorem keyAt_node_empty (v : Std.I64) (l r : Tree) :
    keyAt (Tree.Node v l r) [] = some v.val := rfl

theorem nodeKeys_eq_keysOf (t : Tree) : nodeKeys t = Aegis.BstToGst.keysOf t := by
  induction t with
  | Null => rfl
  | Node v left right ihL ihR =>
    show nodeKeys left ++ v.val :: nodeKeys right
      = keysOf left ++ v.val :: keysOf right
    rw [ihL, ihR]

/-- If a path reaches a non-null node with key `v`, then `v` is a key of the
tree. -/
theorem keyAt_mem (t : Tree) (q : List Move) (v : Int) (h : keyAt t q = some v) :
    v ∈ nodeKeys t := by
  induction t generalizing q with
  | Null =>
    cases q <;> simp [keyAt, getAt] at h
  | Node v0 left right ihLeft ihRight =>
    match q with
    | [] =>
      have hv : v0.val = v := by simpa [keyAt, getAt, keyAt_node_empty] using h
      subst hv
      rw [nodeKeys_eq_keysOf]; exact Aegis.BstToGst.keysOf_mem_node
    | Move.left :: qq =>
      rw [keyAt_node_left] at h
      have := ihLeft qq h
      simp only [nodeKeys, List.mem_append, List.mem_cons]
      exact Or.inl this
    | Move.right :: qq =>
      rw [keyAt_node_right] at h
      have := ihRight qq h
      simp only [nodeKeys, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr this)

def nodeCount : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => nodeCount l + 1 + nodeCount r

def IsBST : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r =>
    (∀ w ∈ nodeKeys l, w < v.val) ∧
      (∀ w ∈ nodeKeys r, v.val < w) ∧
        IsBST l ∧ IsBST r

def Occurs (t : Tree) (v : Int) : Prop := v ∈ nodeKeys t

def IsMaxKey (t : Tree) (v : Int) : Prop := ∀ w ∈ nodeKeys t, w ≤ v

def totalSum (t : Tree) : Int := (nodeKeys t).sum

def sumGreater (t : Tree) (v : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (v < w))).sum

def sumBetween (t : Tree) (lo hi : Int) : Int :=
  ((nodeKeys t).filter (fun w => decide (lo ≤ w ∧ w < hi))).sum

/-! ### Helper lemmas relating the structural definitions to `gstTree` -/

theorem keyAt_eq (t : Tree) (p : List Move) :
    keyAt t p = match getAt t p with
      | Tree.Null => none
      | Tree.Node v _ _ => some v.val := rfl

/-- Under `IsBST` + key range, the `KeysIn` predicate holds for the tree. -/
theorem keysIn_of_range {t : Tree} (hkey_range : ∀ k ∈ nodeKeys t, 0 ≤ k ∧ k ≤ 100) :
    Aegis.BstToGst.KeysIn t := by
  induction t with
  | Null => exact trivial
  | Node v left right ihLeft ihRight =>
    refine ⟨⟨?_, ?_⟩, ihLeft ?_, ihRight ?_⟩
    · exact (hkey_range v.val (by simp only [nodeKeys, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl trivial))).1
    · exact (hkey_range v.val (by simp only [nodeKeys, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl trivial))).2
    · intro k hk
      exact hkey_range k (by simp only [nodeKeys, List.mem_append, List.mem_cons]; exact Or.inl hk)
    · intro k hk
      exact hkey_range k (by simp only [nodeKeys, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr hk))

/-- The sum of keys is bounded by `100 * nodeCount`, hence below `2^63`. -/
theorem keysOf_length_le_nodeCount (t : Tree) :
    (Aegis.BstToGst.keysOf t).length ≤ nodeCount t := by
  induction t with
  | Null => simp [Aegis.BstToGst.keysOf, nodeCount]
  | Node v left right ihLeft ihRight =>
    simp only [Aegis.BstToGst.keysOf, List.length_append, List.length_cons, nodeCount]
    omega

/-- The null pattern of `gstTree t acc` matches that of `t`. -/
theorem getAt_gstTree_null (t : Tree) (acc : Int) :
    ∀ (p : List Move), getAt (Aegis.BstToGst.gstTree t acc) p = Tree.Null ↔
      getAt t p = Tree.Null := by
  induction t generalizing acc with
  | Null => intro p; cases p <;> simp [getAt, Aegis.BstToGst.gstTree]
  | Node vk left right ihLeft ihRight =>
    intro p
    match p with
    | [] => simp [getAt, Aegis.BstToGst.gstTree]
    | Move.left :: q =>
      exact ihLeft _ q
    | Move.right :: q =>
      exact ihRight _ q

/-- Sum of keys strictly greater than `v` in a node's key list equals the sum of
the keys of its right subtree (when the tree is a BST). -/
theorem filterGreatness_eq_treeSumInt_right {v : Std.I64} {l r : Tree}
    (hbst_left : ∀ w ∈ nodeKeys l, w < v.val)
    (hbst_right : ∀ w ∈ nodeKeys r, v.val < w) :
    ((nodeKeys (Tree.Node v l r)).filter (fun w => decide (v.val < w))).sum
      = Aegis.BstToGst.treeSumInt r := by
  have hfilt : (nodeKeys (Tree.Node v l r)).filter (fun w => decide (v.val < w))
      = nodeKeys r := by
    simp only [nodeKeys, List.filter_append, List.filter_cons]
    have h1 : (nodeKeys l).filter (fun w => decide (v.val < w)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw
      simp only [decide_eq_true_eq, not_lt]
      exact le_of_lt (hbst_left w hw)
    have h2 : ((nodeKeys r).filter (fun w => decide (v.val < w))) = nodeKeys r := by
      rw [List.filter_eq_self]
      intro w hw
      simp only [decide_eq_true_eq]
      exact hbst_right w hw
    rw [h1, h2]; simp
  rw [hfilt, Aegis.BstToGst.treeSumInt_eq_sum, nodeKeys_eq_keysOf]

/-- Sum of keys of a node strictly greater than `w`, for `w` smaller than the
node key: includes the node key, all qualifying keys of the left subtree, and
all keys of the right subtree. -/
theorem filterGreatness_node_of_lt {v : Std.I64} {l r : Tree} {w : Int}
    (hwl : ∀ x ∈ nodeKeys l, x < v.val)
    (hwr : ∀ x ∈ nodeKeys r, v.val < x) (hwv : w < v.val) :
    ((nodeKeys (Tree.Node v l r)).filter (fun x => decide (w < x))).sum
      = v.val + ((nodeKeys l).filter (fun x => decide (w < x))).sum
        + Aegis.BstToGst.treeSumInt r := by
  have hfilt : (nodeKeys (Tree.Node v l r)).filter (fun x => decide (w < x))
      = (nodeKeys l).filter (fun x => decide (w < x)) ++ (v.val :: nodeKeys r) := by
    simp only [nodeKeys, List.filter_append, List.filter_cons]
    congr 1
    -- the head piece: since w < v.val, the node key v.val is included
    have hvv : w < v.val := hwv
    have hr_all : ((nodeKeys r).filter (fun x => decide (w < x))) = nodeKeys r := by
      rw [List.filter_eq_self]
      intro x hx
      simp only [decide_eq_true_eq]
      exact lt_trans hwv (hwr x hx)
    simp only [decide_eq_true_eq, if_pos hvv, hr_all]
  rw [hfilt, List.sum_append]
  simp only [List.sum_cons, List.sum_nil]
  rw [Aegis.BstToGst.treeSumInt_eq_sum]
  simp only [nodeKeys_eq_keysOf]
  ring

/-- Sum of keys of a node strictly greater than `w`, for `w` larger than the
node key: only the keys of the right subtree qualify. -/
theorem filterGreatness_node_of_gt {v : Std.I64} {l r : Tree} {w : Int}
    (hwl : ∀ x ∈ nodeKeys l, x < v.val)
    (hwr : ∀ x ∈ nodeKeys r, v.val < x) (hwv : v.val < w) :
    ((nodeKeys (Tree.Node v l r)).filter (fun x => decide (w < x))).sum
      = ((nodeKeys r).filter (fun x => decide (w < x))).sum := by
  have h1 : (nodeKeys l).filter (fun x => decide (w < x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq, not_lt]
    exact le_of_lt (lt_trans (hwl x hx) hwv)
  have h2 : ¬ (w < v.val) := by
    simp only [decide_eq_true_eq, not_lt]; omega
  have hfilt : (nodeKeys (Tree.Node v l r)).filter (fun x => decide (w < x))
      = (nodeKeys l).filter (fun x => decide (w < x)) ++ (nodeKeys r).filter (fun x => decide (w < x)) := by
    have hdecide : decide (w < v.val) = false := by
      rw [decide_eq_false_iff_not]; exact h2
    simp only [nodeKeys, List.filter_append, List.filter_cons, h1, hdecide,
      Bool.false_eq_true, if_false, List.nil_append]
  rw [hfilt, List.sum_append, h1, List.sum_nil, zero_add]

/-- The key formula: at path `p`, the key of `gstTree t acc` equals the key of
`t` at `p`, plus the sum of keys of `t` strictly greater than it, plus the
incoming accumulator `acc`. -/
theorem keyAt_gstTree (t : Tree) (acc : Int) (hacc : 0 ≤ acc)
    (hrange : Aegis.BstToGst.KeysIn t) (hbst : IsBST t)
    (hhi : acc + Aegis.BstToGst.treeSumInt t < 2^63) :
    ∀ (p : List Move) (v : Int), keyAt t p = some v →
      keyAt (Aegis.BstToGst.gstTree t acc) p
        = some (v + (((nodeKeys t).filter (fun w => decide (v < w))).sum) + acc) := by
  induction t generalizing acc with
  | Null => intro p v hv; cases p <;> simp [keyAt, getAt] at hv
  | Node vk left right ihLeft ihRight =>
    -- node key bounds
    have hvlo : 0 ≤ vk.val ∧ vk.val ≤ 100 := hrange.1
    have hrangeLeft : Aegis.BstToGst.KeysIn left := hrange.2.1
    have hrangeRight : Aegis.BstToGst.KeysIn right := hrange.2.2
    have hsl_nonneg : 0 ≤ Aegis.BstToGst.treeSumInt left :=
      Aegis.BstToGst.treeSumInt_nonneg hrangeLeft
    have hsr_nonneg : 0 ≤ Aegis.BstToGst.treeSumInt right :=
      Aegis.BstToGst.treeSumInt_nonneg hrangeRight
    have htreeSum : Aegis.BstToGst.treeSumInt (Tree.Node vk left right)
        = Aegis.BstToGst.treeSumInt left + vk.val + Aegis.BstToGst.treeSumInt right := rfl
    -- bounds for the left-subtree accumulator (acc + treeSumInt r + vk.val)
    have haccLeft_nonneg : 0 ≤ acc + Aegis.BstToGst.treeSumInt right + vk.val := by omega
    have haccLeft_hi : acc + Aegis.BstToGst.treeSumInt right + vk.val < 2^63 := by
      rw [htreeSum] at hhi; omega
    -- bounds for the right-subtree accumulator (= acc)
    have haccRight_hi : acc + Aegis.BstToGst.treeSumInt right < 2^63 := by omega
    -- greater-sum computations for this node
    have hgr_right_eq : ((nodeKeys (Tree.Node vk left right)).filter
        (fun w => decide (vk.val < w))).sum
        = Aegis.BstToGst.treeSumInt right :=
      filterGreatness_eq_treeSumInt_right hbst.1 hbst.2.1
    intro p v hv
    match p with
    | [] =>
      -- keyAt t [] = some v means t = Node vk left right with vk.val = v
      have hvval : vk.val = v := by
        simpa [keyAt, getAt] using hv
      subst hvval
      -- the key of the gstTree node
      have hkeyval : (intToI64 (acc + Aegis.BstToGst.treeSumInt right + vk.val)).val
          = acc + Aegis.BstToGst.treeSumInt right + vk.val :=
        intToI64_val haccLeft_nonneg haccLeft_hi
      -- unfold keyAt on the gstTree node at []
      have hgoal : keyAt (Aegis.BstToGst.gstTree (Tree.Node vk left right) acc) []
          = some (acc + Aegis.BstToGst.treeSumInt right + vk.val) := by
        show keyAt (Tree.Node (intToI64 (acc + Aegis.BstToGst.treeSumInt right + vk.val))
          (Aegis.BstToGst.gstTree left (acc + Aegis.BstToGst.treeSumInt right + vk.val))
          (Aegis.BstToGst.gstTree right acc)) [] = _
        rw [keyAt_node_empty, hkeyval]
      rw [hgoal]
      -- RHS: vk.val + greaterSum + acc
      have hsum : ((nodeKeys (Tree.Node vk left right)).filter
          (fun w => decide (vk.val < w))).sum = Aegis.BstToGst.treeSumInt right :=
        hgr_right_eq
      rw [hsum]; ring_nf
    | Move.left :: q =>
      -- the matched key is a key of the left subtree, hence `< vk.val`
      have hkey_left : keyAt left q = some v := by
        have := hv; rw [keyAt_node_left] at this; exact this
      -- `v` (the left-subtree key) is smaller than the parent key vk.val
      have hvlt : v < vk.val := by
        have hmem : v ∈ nodeKeys left := keyAt_mem left q v hkey_left
        exact hbst.1 v hmem
      -- IH on left subtree
      have ihL := ihLeft (acc + Aegis.BstToGst.treeSumInt right + vk.val)
        haccLeft_nonneg hrangeLeft hbst.2.2.1 (by rw [htreeSum] at hhi; omega) q v hkey_left
      -- unfold keyAt on the left child path
      have hgoal : keyAt (Aegis.BstToGst.gstTree (Tree.Node vk left right) acc)
          (Move.left :: q)
          = keyAt (Aegis.BstToGst.gstTree left (acc + Aegis.BstToGst.treeSumInt right + vk.val))
              q := rfl
      rw [hgoal, ihL]
      -- greater-sum relation for left descendant
      have hgr := filterGreatness_node_of_lt hbst.1 hbst.2.1 hvlt
      rw [hgr]; ring_nf
    | Move.right :: q =>
      have hkey_right : keyAt right q = some v := by
        have := hv; rw [keyAt_node_right] at this; exact this
      have hvgt : vk.val < v := by
        have hmem : v ∈ nodeKeys right := keyAt_mem right q v hkey_right
        exact hbst.2.1 v hmem
      have ihR := ihRight acc hacc hrangeRight hbst.2.2.2 haccRight_hi q v hkey_right
      have hgoal : keyAt (Aegis.BstToGst.gstTree (Tree.Node vk left right) acc)
          (Move.right :: q)
          = keyAt (Aegis.BstToGst.gstTree right acc) q := rfl
      rw [hgoal, ihR]
      have hgr := filterGreatness_node_of_gt hbst.1 hbst.2.1 hvgt
      rw [hgr]

/-- The function returns a result r (it does not fail). For every finite path p of left/right moves from the root (the empty path denotes the root), the node at p in r is Null if and only if the node at p in root is Null. Moreover, for every non-null node u of root, if v is the key of u and p is the path of u, then the node at p in r is non-null and has key v + G(v), where G(v) is the sum of all keys w occurring in root with w > v (and G(v) = 0 if no such key exists).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_1 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v)) := by
  -- the result tree
  refine ⟨Aegis.BstToGst.gstTree root (0#i64), ?_, ?_, ?_⟩
  · -- `bst_to_gst` produces this tree
    have hrange : Aegis.BstToGst.KeysIn root := keysIn_of_range hkey_range
    have hhi : Aegis.BstToGst.treeSumInt root < 2^63 := by
      have hle : Aegis.BstToGst.treeSumInt root ≤ 100 * ((Aegis.BstToGst.keysOf root).length : ℤ) :=
        Aegis.BstToGst.treeSumInt_le hrange
      have hlenZ : ((Aegis.BstToGst.keysOf root).length : ℤ) ≤ (nodeCount root : ℤ) := by
        exact_mod_cast keysOf_length_le_nodeCount root
      have hsizeZ : (nodeCount root : ℤ) ≤ 100 := by exact_mod_cast hsize_hi
      nlinarith [hlenZ, hsizeZ, hle]
    exact Aegis.BstToGst.bst_to_gst_eq root hrange hhi
  · -- the null pattern matches that of `root`
    intro p
    exact getAt_gstTree_null root (0#i64) p
  · -- the key formula
    intro p v hv
    have hrange : Aegis.BstToGst.KeysIn root := keysIn_of_range hkey_range
    have hacc : (0:ℤ) ≤ (0#i64).val := by simp [Std.I64]
    have hhi : (0#i64).val + Aegis.BstToGst.treeSumInt root < 2^63 := by
      have hlo : (0#i64).val = 0 := by simp [Std.I64]
      rw [hlo]
      have hle : Aegis.BstToGst.treeSumInt root ≤ 100 * ((Aegis.BstToGst.keysOf root).length : ℤ) :=
        Aegis.BstToGst.treeSumInt_le hrange
      have hlenZ : ((Aegis.BstToGst.keysOf root).length : ℤ) ≤ (nodeCount root : ℤ) := by
        exact_mod_cast keysOf_length_le_nodeCount root
      have hsizeZ : (nodeCount root : ℤ) ≤ 100 := by exact_mod_cast hsize_hi
      nlinarith [hlenZ, hsizeZ, hle]
    have hkey := keyAt_gstTree root (0#i64) hacc hrange hbst hhi p v hv
    -- rewrite the filter term as `sumGreater` and drop the zero accumulator
    have hsum : ((nodeKeys root).filter (fun w => decide (v < w))).sum = sumGreater root v := rfl
    have hzero : ((0#i64 : Std.I64) : Int) = 0 := by simp [Std.I64]
    rw [hsum, hzero, add_zero] at hkey
    exact hkey

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      (∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) ∧
        (∀ (p : List Move) (v : Int), keyAt root p = some v →
          keyAt r p = some (v + sumGreater root v))) := by
  sorry

/-- For every input satisfying the preconditions, the function returns a result r (an Ok value, not a failure); in particular there is no panic, out-of-bounds access, or 64-bit overflow.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_2 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r) := by
  sorry

/-- The function returns a result r such that for every finite path p of left/right moves from the root, the node at p in r is Null exactly when the node at p in root is Null (so r has the same pattern of present and absent children as root).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_3 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ p : List Move, getAt r p = Tree.Null ↔ getAt root p = Tree.Null) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root, if v is the key of u and u' is the node of r at the same path, then the key of u' is v + sum{ w | w is a key of some node of root and w > v } (the sum is 0 if no key is greater than v).
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_4 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v) := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        keyAt r p = some (v + sumGreater root v)) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that every key y of a non-null node of r satisfies 0 <= y <= S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_5 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ y ∈ nodeKeys r, 0 ≤ y ∧ y ≤ totalSum root) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root with key v, the key of the node at the same path in r is at least v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_6 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v →
        ∃ y : Int, keyAt r p = some y ∧ v ≤ y) := by
  sorry

/-- The function returns a result r such that for every non-null node u of root whose key v is not the maximum key among all keys in root, the key of the node at the same path in r is strictly greater than v.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_7 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p : List Move) (v : Int), keyAt root p = some v → ¬ IsMaxKey root v →
        ∃ y : Int, keyAt r p = some y ∧ v < y) := by
  sorry

/-- Let k_0, k_1, ..., k_{n-1} be the keys of the non-null nodes of root in in-order (left subtree, then node, then right subtree). Let y_0, y_1, ..., y_{n-1} be the keys of the non-null nodes of r in the same in-order. Then for every i with 0 <= i < n-1, y_i >= y_{i+1}.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_8 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (i : Nat) (a b : Int), (nodeKeys r)[i]? = some a →
        (nodeKeys r)[i + 1]? = some b → a ≥ b) := by
  sorry

/-- The function returns a result r such that for any two non-null nodes u and u' of root with keys a < b, if y and y' are the keys of the nodes at their same paths in r, then y - y' = sum{ w | w is a key of some node of root and a <= w < b }.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_9 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∀ (p p' : List Move) (a b y y' : Int), keyAt root p = some a →
        keyAt root p' = some b → a < b → keyAt r p = some y → keyAt r p' = some y' →
          y - y' = sumBetween root a b) := by
  sorry

/-- The function returns results r1 and r2 for root1 and root2. For every key v in the common key set, and for any node u1 of root1 and u2 of root2 both having key v, the key at the same path as u1 in r1 equals the key at the same path as u2 in r2.
  Preconditions: root1 and root2 are binary search trees, each with between 1 and 100 non-null nodes; every key in root1 or root2 is an integer with 0 <= key <= 100; all keys in root1 are pairwise distinct and all keys in root2 are pairwise distinct; and the set of keys of root1 is equal to the set of keys of root2. -/
theorem spec_10 (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v) :
    ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2 := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (root1 root2 : Tree) (hbst1 : IsBST root1) (hbst2 : IsBST root2)
    (hsize1_lo : 1 ≤ nodeCount root1) (hsize1_hi : nodeCount root1 ≤ 100)
    (hsize2_lo : 1 ≤ nodeCount root2) (hsize2_hi : nodeCount root2 ≤ 100)
    (hkey_range : ∀ k, (k ∈ nodeKeys root1 ∨ k ∈ nodeKeys root2) → 0 ≤ k ∧ k ≤ 100)
    (hkey_nd1 : (nodeKeys root1).Nodup) (hkey_nd2 : (nodeKeys root2).Nodup)
    (hkey_set : ∀ v : Int, Occurs root1 v ↔ Occurs root2 v), ∃ r1 r2 : Tree, bst_to_gst root1 = ok r1 ∧ bst_to_gst root2 = ok r2 ∧
      ∀ (p1 p2 : List Move) (v y1 y2 : Int), keyAt root1 p1 = some v →
        keyAt root2 p2 = some v → keyAt r1 p1 = some y1 → keyAt r2 p2 = some y2 →
          y1 = y2) := by
  sorry

/-- Let S be the sum of all keys of non-null nodes of root. The function returns a result r such that there exists a non-null node of r whose key is S.
  Preconditions: root is a binary search tree: for every node, all keys in its left subtree are strictly less than its key and all keys in its right subtree are strictly greater than its key, and the same property holds recursively; the number of non-null nodes in root is between 1 and 100; every key in root is an integer with 0 <= key <= 100; all keys in root are pairwise distinct. -/
theorem spec_11 (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup) :
    ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (root : Tree) (hbst : IsBST root)
    (hsize_lo : 1 ≤ nodeCount root) (hsize_hi : nodeCount root ≤ 100)
    (hkey_range : ∀ k ∈ nodeKeys root, 0 ≤ k ∧ k ≤ 100)
    (hkey_nd : (nodeKeys root).Nodup), ∃ r : Tree, bst_to_gst root = ok r ∧
      ∃ p : List Move, keyAt r p = some (totalSum root)) := by
  sorry

end AegisSpec.BstToGst
