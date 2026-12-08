import Aegis.IsBalanced.Code.Funs

/-
Proof of `spec_2` (balanced-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsBalanced.is_balanced`

LeetCode problem `balanced-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.IsBalanced

open Aegis.IsBalanced (Tree)

def size : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => size l + size r + 1

def h : Tree → Nat
  | Tree.Null => 0
  | Tree.Node _ l r => 1 + max (h l) (h r)

def hdist (l r : Tree) : Nat := Int.natAbs ((h l : Int) - (h r : Int))

def B : Tree → Bool
  | Tree.Null => true
  | Tree.Node _ l r => B l && B r && decide (hdist l r ≤ 1)

def AllValues (P : Int → Prop) : Tree → Prop
  | Tree.Null => True
  | Tree.Node v l r => P v.val ∧ AllValues P l ∧ AllValues P r

def ValuesInBounds (t : Tree) : Prop :=
  AllValues (fun v => -10000 ≤ v ∧ v ≤ 10000) t

def SubtreeOcc (s : Tree) : Tree → Prop
  | Tree.Null => s = Tree.Null
  | Tree.Node v l r => s = Tree.Node v l r ∨ SubtreeOcc s l ∨ SubtreeOcc s r

def SameShape : Tree → Tree → Prop
  | Tree.Null, Tree.Null => True
  | Tree.Node _ l₁ r₁, Tree.Node _ l₂ r₂ => SameShape l₁ l₂ ∧ SameShape r₁ r₂
  | _, _ => False

/-- Define h(t) recursively by h(Null)=0 and h(Node(_, l, r))=1+max(h(l), h(r)). Define B(t) recursively by B(Null)=true and B(Node(_, l, r)) = (B(l) and B(r) and |h(l)-h(r)| <= 1), where |h(l)-h(r)| is the absolute difference of the nonnegative heights. Then for every such root, is_balanced(root) returns a result res and res=true if and only if B(root)=true; equivalently, res=false exactly when B(root)=false.
  Preconditions: root is any Tree satisfying the problem constraints: the number of nodes in root is at most 5000, and every node value v satisfies -10000 <= v <= 10000. -/
theorem spec_1 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root) :
    ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res ∧ (res = true ↔ B root = true) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root), ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res ∧ (res = true ↔ B root = true)) := by
  sorry

/-- `imax` always succeeds. -/
theorem imax_ne (a b : Std.I64) : ∃ c, Aegis.IsBalanced.imax a b = ok c := by
  unfold Aegis.IsBalanced.imax
  split <;> exact ⟨_, rfl⟩

/-- `imax` succeeds and its value is the maximum. -/
theorem imax_val_ne (a b : Std.I64) :
    ∃ c : Std.I64, Aegis.IsBalanced.imax a b = ok c ∧
      @IScalar.val Aeneas.Std.IScalarTy.I64 c = max
        (@IScalar.val Aeneas.Std.IScalarTy.I64 a)
        (@IScalar.val Aeneas.Std.IScalarTy.I64 b) := by
  unfold Aegis.IsBalanced.imax
  split_ifs with hab
  · refine ⟨b, rfl, ?_⟩
    have hlt : @IScalar.val Aeneas.Std.IScalarTy.I64 a <
        @IScalar.val Aeneas.Std.IScalarTy.I64 b :=
      (IScalar.lt_equiv a b).mp hab
    rw [max_eq_right (le_of_lt hlt)]
  · refine ⟨a, rfl, ?_⟩
    have hle : @IScalar.val Aeneas.Std.IScalarTy.I64 b ≤
        @IScalar.val Aeneas.Std.IScalarTy.I64 a := by
      by_contra hc
      exact hab ((IScalar.lt_equiv a b).mpr (not_le.mp hc))
    exact (Int.max_eq_left hle).symm

open Aeneas.Std in
theorem tryMk64_ok (x : ℤ) (h1 : -2 ^ (64 - 1) ≤ x) (h2 : x < 2 ^ (64 - 1)) :
    ∃ v : Std.I64, Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64 x = ok v ∧
      @IScalar.val Aeneas.Std.IScalarTy.I64 v = x := by
  have hb : Aeneas.Std.IScalar.check_bounds Aeneas.Std.IScalarTy.I64 x = true := by
    show decide (-2 ^ (IScalarTy.I64.numBits - 1) ≤ x ∧ x < 2 ^ (IScalarTy.I64.numBits - 1)) = true
    have hnb : IScalarTy.I64.numBits = 64 := rfl
    rw [hnb, Bool.decide_iff]
    exact ⟨h1, h2⟩
  refine ⟨@Aeneas.Std.IScalar.ofIntCore Aeneas.Std.IScalarTy.I64 x
    (Aeneas.Std.IScalar.check_bounds_imp_inBounds hb), ?_, ?_⟩
  · unfold Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    simp only [hb]
    rfl
  · exact Aeneas.Std.IScalar.ofInt_val_eq ⟨h1, h2⟩

/-- Subtraction of two `Std.I64` values whose signed difference is in range succeeds. -/
theorem sub_ne (a b : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ (@IScalar.val Aeneas.Std.IScalarTy.I64 a
        - @IScalar.val Aeneas.Std.IScalarTy.I64 b : ℤ))
    (h2 : (@IScalar.val Aeneas.Std.IScalarTy.I64 a
        - @IScalar.val Aeneas.Std.IScalarTy.I64 b : ℤ) < 2 ^ (64 - 1)) :
    ∃ v : Std.I64, (a - b : Result Std.I64) = ok v ∧
      @IScalar.val Aeneas.Std.IScalarTy.I64 v =
        @IScalar.val Aeneas.Std.IScalarTy.I64 a -
          @IScalar.val Aeneas.Std.IScalarTy.I64 b := by
  have := tryMk64_ok (@IScalar.val Aeneas.Std.IScalarTy.I64 a
      - @IScalar.val Aeneas.Std.IScalarTy.I64 b) h1 h2
  obtain ⟨v, hv, hvv⟩ := this
  refine ⟨v, ?_, hvv⟩
  show Aeneas.Std.IScalar.sub a b = ok v
  rw [show Aeneas.Std.IScalar.sub a b = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
    (@IScalar.val Aeneas.Std.IScalarTy.I64 a - @IScalar.val Aeneas.Std.IScalarTy.I64 b) from rfl, hv]

/-- Adding a `Std.I64` constant whose sum is in range succeeds. -/
theorem add_ne (a c : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ (@IScalar.val Aeneas.Std.IScalarTy.I64 a
        + @IScalar.val Aeneas.Std.IScalarTy.I64 c : ℤ))
    (h2 : (@IScalar.val Aeneas.Std.IScalarTy.I64 a
        + @IScalar.val Aeneas.Std.IScalarTy.I64 c : ℤ) < 2 ^ (64 - 1)) :
    ∃ v : Std.I64, (a + c : Result Std.I64) = ok v ∧
      @IScalar.val Aeneas.Std.IScalarTy.I64 v =
        @IScalar.val Aeneas.Std.IScalarTy.I64 a +
          @IScalar.val Aeneas.Std.IScalarTy.I64 c := by
  have := tryMk64_ok (@IScalar.val Aeneas.Std.IScalarTy.I64 a
      + @IScalar.val Aeneas.Std.IScalarTy.I64 c) h1 h2
  obtain ⟨v, hv, hvv⟩ := this
  refine ⟨v, ?_, hvv⟩
  show Aeneas.Std.IScalar.add a c = ok v
  rw [show Aeneas.Std.IScalar.add a c = Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalarTy.I64
    (@IScalar.val Aeneas.Std.IScalarTy.I64 a + @IScalar.val Aeneas.Std.IScalarTy.I64 c) from rfl, hv]

/-- The AEGES `iabs` always succeeds for in-range arguments. -/
theorem iabs_ne (a : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ -( @IScalar.val Aeneas.Std.IScalarTy.I64 a : ℤ))
    (h2 : -( @IScalar.val Aeneas.Std.IScalarTy.I64 a : ℤ) < 2 ^ (64 - 1)) :
    ∃ d : Std.I64, Aegis.IsBalanced.iabs a = ok d := by
  unfold Aegis.IsBalanced.iabs
  split_ifs with ha
  · -- branch: a < 0, value is 0 - a = ok of (-val a)
    obtain ⟨v, hv, _⟩ := sub_ne (0#i64) a (by
      simpa using h1) (by simpa using h2)
    exact ⟨v, hv⟩
  · exact ⟨a, rfl⟩

/-- `combine` always succeeds (for in-range arguments). -/
theorem combine_ne (lh rh : Std.I64)
    (hl1 : -1 ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 lh)
    (hr1 : -1 ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 rh)
    (hlb : @IScalar.val Aeneas.Std.IScalarTy.I64 lh ≤ 2 ^ 63 - 2)
    (hrb : @IScalar.val Aeneas.Std.IScalarTy.I64 rh ≤ 2 ^ 63 - 2)
    (hd1 : -2 ^ (64 - 1) ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 lh
        - @IScalar.val Aeneas.Std.IScalarTy.I64 rh)
    (hd2 : @IScalar.val Aeneas.Std.IScalarTy.I64 lh
        - @IScalar.val Aeneas.Std.IScalarTy.I64 rh < 2 ^ (64 - 1)) :
    ∃ c : Std.I64, Aegis.IsBalanced.combine lh rh = ok c ∧
      (-1 : ℤ) ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 c ∧
      (@IScalar.val Aeneas.Std.IScalarTy.I64 c : ℤ) ≤
        max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
          (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) + 1 := by
  unfold Aegis.IsBalanced.combine
  have h63 : (2 : ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
  split_ifs with hl hr hdiff
  · have hm1 : (-1 : ℤ) ≤ max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
        (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) := le_max_of_le_left hl1
    refine ⟨I64.ofInt (-1) (by decide), rfl, ?_, ?_⟩
    · exact le_of_eq (rfl : @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1).symm
    · rw [show @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1 from rfl]
      linarith
  · have hm1 : (-1 : ℤ) ≤ max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
        (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) := le_max_of_le_left hl1
    refine ⟨I64.ofInt (-1) (by decide), rfl, ?_, ?_⟩
    · exact le_of_eq (rfl : @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1).symm
    · rw [show @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1 from rfl]
      linarith
  · -- diff in range, compute iabs
    obtain ⟨diff, hdiffok, hdiffeq⟩ := sub_ne lh rh hd1 hd2
    rw [hdiffok]
    simp only [Std.pure_bind]
    have hd1' : -2 ^ (64 - 1) ≤ -( @IScalar.val Aeneas.Std.IScalarTy.I64 diff : ℤ) := by
      rw [hdiffeq, h63]; linarith
    have hd2' : -( @IScalar.val Aeneas.Std.IScalarTy.I64 diff : ℤ) < 2 ^ (64 - 1) := by
      rw [hdiffeq, h63]; linarith
    obtain ⟨adiff, hadiff⟩ := iabs_ne diff hd1' hd2'
    rw [hadiff]
    simp only [Std.pure_bind]
    split_ifs with hd
    · have hm1 : (-1 : ℤ) ≤ max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
          (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) := le_max_of_le_left hl1
      refine ⟨I64.ofInt (-1) (by decide), rfl, ?_, ?_⟩
      · exact le_of_eq (rfl : @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1).symm
      · rw [show @IScalar.val Aeneas.Std.IScalarTy.I64 (I64.ofInt (-1) (by decide)) = -1 from rfl]
        linarith
    · -- imax lh rh, then +1
      obtain ⟨i, hik, hival⟩ := imax_val_ne lh rh
      rw [hik]
      simp only [Std.pure_bind]
      have h11 : @IScalar.val Aeneas.Std.IScalarTy.I64 (1#i64) = 1 := rfl
      have hi1 : -2 ^ (64 - 1) ≤
          (@IScalar.val Aeneas.Std.IScalarTy.I64 i
            + @IScalar.val Aeneas.Std.IScalarTy.I64 (1#i64) : ℤ) := by
        rw [h11, hival, h63]
        have hge : (-1 : ℤ) ≤ max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
            (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) := le_max_of_le_left hl1
        linarith
      have hi2 : (@IScalar.val Aeneas.Std.IScalarTy.I64 i
            + @IScalar.val Aeneas.Std.IScalarTy.I64 (1#i64) : ℤ) <
          2 ^ (64 - 1) := by
        have h11 : @IScalar.val Aeneas.Std.IScalarTy.I64 (1#i64) = 1 := rfl
        rw [h11, hival, h63]
        have hle : max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
            (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) ≤ 2 ^ 63 - 2 :=
          max_le hlb hrb
        linarith
      obtain ⟨v, hv, hvv⟩ := add_ne i (1#i64) hi1 hi2
      have hvv1 : @IScalar.val Aeneas.Std.IScalarTy.I64 v
          = max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
            (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) + 1 := by
        rw [hvv, h11, hival]
      have hge : (-1 : ℤ) ≤ max (@IScalar.val Aeneas.Std.IScalarTy.I64 lh)
          (@IScalar.val Aeneas.Std.IScalarTy.I64 rh) := le_max_of_le_left hl1
      refine ⟨v, hv, ?_, ?_⟩
      · rw [hvv1]; linarith
      · rw [hvv1]

/-- `height t` always succeeds, with value at most `size t` when `size t ≤ N`. -/
theorem height_ne (t : Aegis.IsBalanced.Tree) (N : Nat) (hN : size t ≤ N)
    (hN2 : (N : ℤ) ≤ 2 ^ 63 - 2) :
    ∃ i : Std.I64, Aegis.IsBalanced.height t = ok i ∧
      (-1 : ℤ) ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 i ∧
      (@IScalar.val Aeneas.Std.IScalarTy.I64 i : ℤ) ≤ (size t : ℤ) := by
  induction t with
  | Null =>
    refine ⟨0#i64, by unfold Aegis.IsBalanced.height; rfl, ?_, ?_⟩
    · simp
    · simp
  | Node v l r ihl ihr =>
    have hln : size l ≤ N := le_trans (by simp only [size]; omega) hN
    have hrn : size r ≤ N := le_trans (by simp only [size]; omega) hN
    obtain ⟨li, hli, hli1, hliN⟩ := ihl hln
    obtain ⟨ri, hri, hri1, hriN⟩ := ihr hrn
    have h63 : (2 : ℤ) ^ (64 - 1) = 2 ^ 63 := by norm_num
    have hN2' : (N : ℤ) ≤ 2 ^ 63 - 2 := hN2
    have hliub : @IScalar.val Aeneas.Std.IScalarTy.I64 li ≤ 2 ^ 63 - 2 := by
      have : (@IScalar.val Aeneas.Std.IScalarTy.I64 li : ℤ) ≤ (N : ℤ) :=
        le_trans hliN (by exact_mod_cast hln)
      linarith
    have hrib : @IScalar.val Aeneas.Std.IScalarTy.I64 ri ≤ 2 ^ 63 - 2 := by
      have : (@IScalar.val Aeneas.Std.IScalarTy.I64 ri : ℤ) ≤ (N : ℤ) :=
        le_trans hriN (by exact_mod_cast hrn)
      linarith
    have hd1 : -2 ^ (64 - 1) ≤ @IScalar.val Aeneas.Std.IScalarTy.I64 li
        - @IScalar.val Aeneas.Std.IScalarTy.I64 ri := by
      rw [h63]; linarith
    have hd2 : @IScalar.val Aeneas.Std.IScalarTy.I64 li
        - @IScalar.val Aeneas.Std.IScalarTy.I64 ri < 2 ^ (64 - 1) := by
      rw [h63]; linarith
    have heq : Aegis.IsBalanced.height (Tree.Node v l r) =
        (do let lh ← Aegis.IsBalanced.height l;
            let rh ← Aegis.IsBalanced.height r;
            Aegis.IsBalanced.combine lh rh) := by
      simp only [Aegis.IsBalanced.height]
    rw [heq, hli, hri]
    simp only [Std.pure_bind]
    obtain ⟨c, hc, hclow, hcub⟩ := combine_ne li ri hli1 hri1 hliub hrib hd1 hd2
    refine ⟨c, hc, ?_, ?_⟩
    · exact hclow
    · have hsize : ((size (Tree.Node v l r) : ℤ)) =
          (size l : ℤ) + (size r : ℤ) + 1 := by simp only [size]; push_cast; ring
      have hmax : max (@IScalar.val Aeneas.Std.IScalarTy.I64 li)
          (@IScalar.val Aeneas.Std.IScalarTy.I64 ri)
          ≤ (size l : ℤ) + (size r : ℤ) := by
        apply max_le
        · linarith
        · linarith
      rw [hsize]
      exact le_trans hcub (by linarith)

/-- is_balanced(root) returns a result, either true or false; it does not fail.
  Preconditions: root is any finite Tree with at most 5000 nodes; node values may be arbitrary i64 values. -/
theorem spec_2 (root : Tree) (hsize : size root ≤ 5000) :
    ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res := by
  obtain ⟨i, hi, _, _⟩ := height_ne root 5000 hsize (by norm_num)
  refine ⟨decide (i ≥ 0#i64), ?_⟩
  unfold Aegis.IsBalanced.is_balanced
  rw [hi]
  exact Std.pure_bind i (fun i => ok (decide (i ≥ 0#i64)))

theorem spec_2_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000), ∃ res : Bool, Aegis.IsBalanced.is_balanced root = ok res) := by
  sorry

/-- Whenever is_balanced(root) returns a result res with res=true, for every subtree occurrence s of root that is of the form Node(v, l, r), the heights of l and r differ by at most 1, i.e. |h(l)-h(r)| <= 1. Here h(Null)=0, h(Node(_,a,b))=1+max(h(a),h(b)), and a subtree occurrence means any tree obtained by following zero or more left or right child pointers from root, with root itself included.
  Preconditions: root is any Tree satisfying the problem constraints: the number of nodes in root is at most 5000 and all node values are in [-10000,10000]. -/
theorem spec_3 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok true) :
    ∀ s : Tree, SubtreeOcc s root → ∀ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r → hdist l r ≤ 1 := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok true), ∀ s : Tree, SubtreeOcc s root → ∀ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r → hdist l r ≤ 1) := by
  sorry

/-- Whenever is_balanced(root) returns a result res with res=false, there exists a subtree occurrence s of root of the form Node(v, l, r) such that |h(l)-h(r)| > 1, where h(Null)=0, h(Node(_,a,b))=1+max(h(a),h(b)), and a subtree occurrence means any tree obtained by following zero or more left or right child pointers from root, with root itself included.
  Preconditions: root is any Tree satisfying the problem constraints: the number of nodes in root is at most 5000 and all node values are in [-10000,10000]. -/
theorem spec_4 (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok false) :
    ∃ s : Tree, SubtreeOcc s root ∧ ∃ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r ∧ 1 < hdist l r := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (root : Tree) (hsize : size root ≤ 5000) (hvals : ValuesInBounds root)
    (hres : Aegis.IsBalanced.is_balanced root = ok false), ∃ s : Tree, SubtreeOcc s root ∧ ∃ (v : Std.I64) (l r : Tree),
      s = Tree.Node v l r ∧ 1 < hdist l r) := by
  sorry

/-- Whenever is_balanced(root1) returns a result res1 and is_balanced(root2) returns a result res2, res1 = res2.
  Preconditions: root1 and root2 are Trees with the same shape, meaning they have Null at exactly the same positions and Node at exactly the same positions, while stored i64 values may differ; each has at most 5000 nodes. -/
theorem spec_5 (root1 root2 : Tree) (hshape : SameShape root1 root2)
    (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
    (res1 res2 : Bool)
    (hres1 : Aegis.IsBalanced.is_balanced root1 = ok res1)
    (hres2 : Aegis.IsBalanced.is_balanced root2 = ok res2) :
    res1 = res2 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (root1 root2 : Tree) (hshape : SameShape root1 root2)
    (hsize1 : size root1 ≤ 5000) (hsize2 : size root2 ≤ 5000)
    (res1 res2 : Bool)
    (hres1 : Aegis.IsBalanced.is_balanced root1 = ok res1)
    (hres2 : Aegis.IsBalanced.is_balanced root2 = ok res2), res1 = res2) := by
  sorry

end AegisSpec.IsBalanced
