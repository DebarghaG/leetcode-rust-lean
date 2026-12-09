import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_1` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.IsValidSequence.is_valid_sequence`

LeetCode problem `check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.IsValidSequence

  open Aegis.IsValidSequence

  def AllDigits : Tree → Prop
    | Tree.Null => True
    | Tree.Node v l r => 0 ≤ v.val ∧ v.val ≤ 9 ∧ AllDigits l ∧ AllDigits r

  def ArrDigits (arr : Slice Std.I64) : Prop :=
    ∀ (i : Nat) (h : i < arr.val.length), 0 ≤ (arr.val[i]'h).val ∧ (arr.val[i]'h).val ≤ 9

  def IsLeaf (t : Tree) : Prop := ∃ v, t = Tree.Node v Tree.Null Tree.Null

  def IsChild (p c : Tree) : Prop := ∃ v l r, p = Tree.Node v l r ∧ (c = l ∨ c = r)

  def IsRootLeafPath : Tree → List Tree → Prop
    | _, [] => False
    | t, [n] => n = t ∧ IsLeaf n
    | t, n :: m :: rest => n = t ∧ IsChild n m ∧ IsRootLeafPath m (m :: rest)

  def NodeVals : List Tree → List Int
    | [] => []
    | Tree.Node v _ _ :: rest => v.val :: NodeVals rest
    | Tree.Null :: rest => NodeVals rest

  def TreeHeight : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ l r => 1 + max (TreeHeight l) (TreeHeight r)

  def MinDepth : Tree → Nat
    | Tree.Null => 0
    | Tree.Node _ Tree.Null Tree.Null => 1
    | Tree.Node _ Tree.Null r => 1 + MinDepth r
    | Tree.Node _ l Tree.Null => 1 + MinDepth l
    | Tree.Node _ l r => 1 + min (MinDepth l) (MinDepth r)

  def AtMostOneChild : Tree → Prop
    | Tree.Null => True
    | Tree.Node _ l r => (l = Tree.Null ∨ r = Tree.Null) ∧ AtMostOneChild l ∧ AtMostOneChild r

  def AllNodesEq (v : Int) : Tree → Prop
    | Tree.Null => True
    | Tree.Node w l r => w.val = v ∧ AllNodesEq v l ∧ AllNodesEq v r

  -- ===================================================================
  -- Helper lemmas about `valid_from`, used to prove `spec_1`.
  -- ===================================================================

  namespace IsValidSequenceHelpers

 /-- `Slice.index_usize arr i = ok (arr.val[i])` when `i` is in bounds. -/
  theorem index_usize_eq (arr : Slice Std.I64) (i : Std.Usize)
      (h : (i:Nat) < arr.val.length) :
      Slice.index_usize arr i = ok (arr.val[(i:Nat)]'h) := by
    have key : (arr[i]? : Option Std.I64) = some (arr.val[(i:Nat)]'h) := by
      show (arr.val[(i:Nat)]? : Option Std.I64) = some (arr.val[(i:Nat)]'h)
      exact List.getElem?_eq_getElem h
    unfold Slice.index_usize
    rw [key]

/-- Unfolding of `IsRootLeafPath` on a nonempty list: a path from `t` whose head is `n`
    forces `n = t`, and the remainder of the list is a path from `n` (when `n` has a child)
    or `n` is a leaf. -/
  theorem isRootLeafPath_cons_head {t n : Tree} {l : List Tree}
      (h : IsRootLeafPath t (n :: l)) :
      n = t ∧ (match l with
        | [] => IsLeaf n
        | m :: rest => IsChild n m ∧ IsRootLeafPath m (m :: rest)) := by
    cases l with
    | nil => exact h
    | cons m rest => exact h

/-- `idx + 1#usize = ok ⟨idx+1, _⟩` when in bounds. -/
  theorem uscalar_add_one (idx : Std.Usize)
      (h : (idx:Nat) + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize) :
      (idx + 1#usize : Result Std.Usize)
        = ok (⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ h⟩ : Std.Usize) := by
    show idx.add (1#usize) = _
    unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      Aeneas.Std.UScalar.check_bounds
    have hb : ((idx:Nat) + 1 < 2 ^ Std.UScalarTy.Usize.numBits) :=
      UScalar.bound_suffices Std.UScalarTy.Usize _ h
    simp only [decide_eq_true_eq]
    have hb2 : (idx:Nat) + ((1#usize : Std.Usize).val) < 2 ^ Std.UScalarTy.Usize.numBits := by
      simpa using hb
    rw [dif_pos hb2]
    rfl

/-- `valid_from` never fails (returns `ok true` or `ok false`) when `idx` is in bounds
    and the array length fits in the scalar size. -/
  theorem valid_from_ok (arr : Slice Std.I64) :
      ∀ (node : Tree) (idx : Std.Usize), (idx:Nat) < arr.val.length →
        arr.val.length ≤ Std.UScalar.cMax Std.UScalarTy.Usize →
        valid_from node arr idx = ok true ∨ valid_from node arr idx = ok false := by
    intro node
    induction node with
    | Null =>
      intro idx hlt _hc
      right
      unfold valid_from
      have hnotge : ¬ (idx ≥ Slice.len arr) := by
        intro hcontra
        have hval : (Slice.len arr).val ≤ (idx).val := UScalar.le_equiv _ _ |>.mp hcontra
        have hlen : (Slice.len arr).val = arr.val.length := rfl
        omega
      rw [if_neg hnotge]
    | Node v left right ihl ihr =>
      intro idx hlt hc
      have hbound : (idx:Nat) + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by omega
      have hlen : (Slice.len arr).val = arr.val.length := rfl
      have hnotge : ¬ (idx ≥ Slice.len arr) := by
        intro hcontra
        have hval : (Slice.len arr).val ≤ (idx).val := UScalar.le_equiv _ _ |>.mp hcontra
        rw [hlen] at hval
        omega
      unfold valid_from
      rw [if_neg hnotge]
      rw [show arr.index_usize idx = ok (arr.val[(idx:Nat)]'hlt) from index_usize_eq arr idx hlt]
      rw [uscalar_add_one idx hbound]
      simp only [bind_ok]
      by_cases hv : (v.val = (arr.val[(idx:Nat)]'hlt).val)
      · -- value matches: proceed
        have hveq : v = (arr.val[(idx:Nat)]'hlt) := IScalar.val_eq_imp v _ hv
        rw [if_neg (show ¬ ((v != (arr.val[(idx:Nat)]'hlt)) = true) by
          simp [hveq])]
        by_cases hlast : ((idx:Nat) + 1 = arr.val.length)
        · -- leaf case
          have hcond2 : ((⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ : Std.Usize) = Slice.len arr) ↔ ((idx:Nat)+1 = arr.val.length) := by
            constructor
            · intro h
              have := congrArg Std.UScalar.val h
              rw [hlen] at this; exact this
            · intro h
              have hval2 : ((⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ : Std.Usize)).val = (Slice.len arr).val := by
                rw [hlen]; exact h
              exact UScalar.val_eq_imp_iff.mpr hval2
          rw [if_pos (hcond2.mpr hlast)]
          cases left with
          | Null =>
            cases right with
            | Null => left; rfl
            | Node _ _ _ => right; rfl
          | Node _ _ _ => right; rfl
        · -- recursive case
          have hlt2 : (idx:Nat) + 1 < arr.val.length := by omega
          have hcond2 : ((⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ : Std.Usize) = Slice.len arr) ↔ ((idx:Nat)+1 = arr.val.length) := by
            constructor
            · intro h
              have := congrArg Std.UScalar.val h
              rw [hlen] at this; exact this
            · intro h
              have hval2 : ((⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ : Std.Usize)).val = (Slice.len arr).val := by
                rw [hlen]; exact h
              exact UScalar.val_eq_imp_iff.mpr hval2
          rw [if_neg (fun h => hlast (hcond2.mp h))]
          have hidx : ((⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ : Std.Usize)).val < arr.val.length := by
            show (idx:Nat)+1 < arr.val.length; exact hlt2
          rcases ihl _ hidx hc with hL | hL
          · left
            rw [hL, bind_ok, if_pos rfl]
          · rcases ihr _ hidx hc with hR | hR
            · left
              rw [hL, hR, bind_ok]
              simp
            · right
              rw [hL, hR, bind_ok]
              simp
      · -- value mismatch: ok false
        rw [if_pos (by simp [hv] : (v != (arr.val[(idx:Nat)]'hlt)) = true)]
        right; rfl

 /-- Characterization of `valid_from = ok true` as a relative root-to-leaf path matching
    the suffix `arr.val.drop idx`. -/
  theorem valid_from_iff (arr : Slice Std.I64) :
      ∀ (node : Tree) (idx : Std.Usize), (idx:Nat) < arr.val.length →
        arr.val.length ≤ Std.UScalar.cMax Std.UScalarTy.Usize →
        (valid_from node arr idx = ok true ↔
          ∃ ns : List Tree,
            IsRootLeafPath node ns ∧ ns.length + (idx:Nat) = arr.val.length ∧
              NodeVals ns = (arr.val.drop (idx:Nat)).map (fun x => x.val)) := by
    intro node
    induction node with
    | Null =>
      intro idx hlt _hc
      constructor
      · intro h
        unfold valid_from at h
        exact absurd h (by simp)
      · rintro ⟨ns, hrp, _, _⟩
        cases ns with
        | nil => exact absurd hrp (by simp [IsRootLeafPath])
        | cons n rest =>
          cases rest with
          | nil =>
            have hn : n = Tree.Null := hrp.1
            exact absurd hrp.2 (by rw [hn]; simp [IsLeaf])
          | cons m rest' =>
            have hn : n = Tree.Null := hrp.1
            exact absurd hrp.2.1 (by rw [hn]; simp [IsChild])
    | Node v left right ihl ihr =>
      intro idx hlt hc
      have hbound : (idx:Nat) + 1 ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by omega
      have hlen : (Slice.len arr).val = arr.val.length := rfl
      have hnotge : ¬ (idx ≥ Slice.len arr) := by
        intro hcontra
        have hval : (Slice.len arr).val ≤ (idx).val := UScalar.le_equiv _ _ |>.mp hcontra
        rw [hlen] at hval
        omega
      unfold valid_from
      rw [if_neg hnotge]
      set expected : Std.I64 := arr.val[(idx:Nat)]'hlt with hexp
      rw [show arr.index_usize idx = ok expected from index_usize_eq arr idx hlt]
      simp only []
      rw [uscalar_add_one idx hbound]
      simp only [bind_ok]
      set i2 : Std.Usize := ⟨(idx:Nat) + 1, UScalar.bound_suffices Std.UScalarTy.Usize _ hbound⟩ with hi2
      have hival : (i2:Nat) = (idx:Nat) + 1 := rfl
      have hcond : (i2 = arr.len) ↔ ((idx:Nat) + 1 = arr.val.length) := by
        constructor
        · intro h
          have := congrArg Std.UScalar.val h
          rw [hival, hlen] at this
          exact this
        · intro h
          have hval : (i2:Nat) = (arr.len : Nat) := by rw [hival, hlen]; exact h
          exact UScalar.val_eq_imp_iff.mpr hval
      have hdrop : (arr.val.drop (idx:Nat)) = expected :: arr.val.drop ((idx:Nat)+1) := by
        rw [hexp]; exact List.drop_eq_getElem_cons hlt
      rcases eq_or_ne (v.val) (expected.val) with hv | hv
      case Node.inl =>
        rw [if_neg (by simp [hv] : ¬ ((v != expected) = true))]
        by_cases hlast : (idx:Nat) + 1 = arr.val.length
        · -- base: leaf
          rw [if_pos (hcond.mpr hlast)]
          constructor
          · intro h
            cases left with
            | Null =>
              cases right with
              | Null =>
                refine ⟨[Tree.Node v Tree.Null Tree.Null], ⟨rfl, ⟨v, rfl⟩⟩, ?_, ?_⟩
                · simp; omega
                · simp only [NodeVals]
                  have hdropnil : arr.val.drop ((idx:Nat)+1) = [] := by
                    rw [List.drop_eq_nil_iff]; omega
                  rw [hdrop, hdropnil]
                  simp [hv]
              | Node a _ _ => simp at h
            | Node a _ _ => simp at h
          · rintro ⟨ns, hrp, hlen_eq, hvals⟩
            cases ns with
            | nil => exact absurd hrp (by simp [IsRootLeafPath])
            | cons n rest =>
              cases rest with
              | nil =>
                have hn : n = Tree.Node v left right := hrp.1
                have hleaf : IsLeaf n := hrp.2
                obtain ⟨w, hw⟩ := hleaf
                rw [hn] at hw
                injection hw with hv2 hl hr
                subst hl; subst hr
                rfl
              | cons m rest' =>
                have hlen1 : (n :: m :: rest').length + (idx:Nat) = arr.val.length := hlen_eq
                simp only [List.length_cons] at hlen1
                omega
        · -- recursive
          have hne : ¬ (i2 = arr.len) := fun h => hlast (hcond.mp h)
          rw [if_neg hne]
          have hlt2 : (idx:Nat) + 1 < arr.val.length := by omega
          have hdropmap : (arr.val.drop (idx:Nat)).map (fun x => x.val)
              = expected.val :: (arr.val.drop ((idx:Nat)+1)).map (fun x => x.val) := by
            conv_lhs => rw [hdrop]
            simp
          have hleft := ihl i2 hlt2 hc
          have hright := ihr i2 hlt2 hc
          rw [show ((i2:Nat)) = (idx:Nat)+1 from hival] at hleft hright
          have hblock : ((do let b ← valid_from left arr i2; if b then (ok true : Result Bool) else valid_from right arr i2) : Result Bool) = ok true ↔ (valid_from left arr i2 = ok true) ∨ (valid_from left arr i2 = ok false ∧ valid_from right arr i2 = ok true) := by
            rcases valid_from_ok arr left i2 hlt2 hc with hL | hL
            · rw [hL, bind_ok, if_pos rfl]
              exact iff_of_true rfl (Or.inl rfl)
            · rw [hL, bind_ok, if_neg (show ¬ ((false : Bool) = true) by decide)]
              rcases valid_from_ok arr right i2 hlt2 hc with hR | hR
              · rw [hR]
                exact iff_of_true rfl (Or.inr ⟨by simp, rfl⟩)
              · rw [hR]
                refine iff_of_false ?_ ?_
                · simp
                · rintro (h | ⟨_, h'⟩)
                  · simp at h
                  · exact absurd h' (by simp)
          rw [hblock]
          constructor
          · rintro (hL | ⟨hL, hR⟩)
            · obtain ⟨ns, hrp, hlen_eq, hvals⟩ := hleft.mp hL
              cases ns with
              | nil => exact absurd hrp (by simp [IsRootLeafPath])
              | cons n' rest =>
                cases rest with
                | nil =>
                  have hn : n' = left := hrp.1
                  have hleaf : IsLeaf n' := hrp.2
                  refine ⟨Tree.Node v left right :: (n' :: []), ?_, ?_, ?_⟩
                  · exact ⟨rfl, ⟨v, left, right, rfl, Or.inl hn⟩, rfl, hleaf⟩
                  · simp only [List.length_cons, List.length_nil] at hlen_eq ⊢; omega
                  · rw [hdropmap]; simp only [NodeVals]; rw [hv]; exact congrArg _ hvals
                | cons m rest' =>
                  have hn : n' = left := hrp.1
                  have hchild : IsChild n' m := hrp.2.1
                  have hrp2 : IsRootLeafPath m (m :: rest') := hrp.2.2
                  refine ⟨Tree.Node v left right :: (n' :: m :: rest'), ?_, ?_, ?_⟩
                  · exact ⟨rfl, ⟨v, left, right, rfl, Or.inl hn⟩, rfl, hchild, hrp2⟩
                  · simp only [List.length_cons] at hlen_eq ⊢; omega
                  · rw [hdropmap]; simp only [NodeVals]; rw [hv]; exact congrArg _ hvals
            · obtain ⟨ns, hrp, hlen_eq, hvals⟩ := hright.mp hR
              cases ns with
              | nil => exact absurd hrp (by simp [IsRootLeafPath])
              | cons n' rest =>
                cases rest with
                | nil =>
                  have hn : n' = right := hrp.1
                  have hleaf : IsLeaf n' := hrp.2
                  refine ⟨Tree.Node v left right :: (n' :: []), ?_, ?_, ?_⟩
                  · exact ⟨rfl, ⟨v, left, right, rfl, Or.inr hn⟩, rfl, hleaf⟩
                  · simp only [List.length_cons, List.length_nil] at hlen_eq ⊢; omega
                  · rw [hdropmap]; simp only [NodeVals]; rw [hv]; exact congrArg _ hvals
                | cons m rest' =>
                  have hn : n' = right := hrp.1
                  have hchild : IsChild n' m := hrp.2.1
                  have hrp2 : IsRootLeafPath m (m :: rest') := hrp.2.2
                  refine ⟨Tree.Node v left right :: (n' :: m :: rest'), ?_, ?_, ?_⟩
                  · exact ⟨rfl, ⟨v, left, right, rfl, Or.inr hn⟩, rfl, hchild, hrp2⟩
                  · simp only [List.length_cons] at hlen_eq ⊢; omega
                  · rw [hdropmap]; simp only [NodeVals]; rw [hv]; exact congrArg _ hvals
          · rintro ⟨ns, hrp, hlen_eq, hvals⟩
            cases ns with
            | nil => exact absurd hrp (by simp [IsRootLeafPath])
            | cons n rest =>
              cases rest with
              | nil =>
                have hn : n = Tree.Node v left right := hrp.1
                have hleaf : IsLeaf n := hrp.2
                obtain ⟨w, hw⟩ := hleaf
                rw [hn] at hw
                injection hw with hv2 hl hr
                subst hl; subst hr
                simp only [List.length_cons, List.length_nil] at hlen_eq
                omega
              | cons m rest' =>
                have hn : n = Tree.Node v left right := hrp.1
                have hchild : IsChild n m := hrp.2.1
                have hrp2 : IsRootLeafPath m (m :: rest') := hrp.2.2
                obtain ⟨v', l', r', hvne, hchild_choice⟩ := hchild
                rw [hn] at hvne
                injection hvne with hv2 hl hr
                subst hv2; subst hl; subst hr
                have hvalstail : NodeVals (m :: rest')
                    = List.map (fun x => x.val) (arr.val.drop ((idx:Nat)+1)) := by
                  have hnv : NodeVals (n :: m :: rest') = v.val :: NodeVals (m :: rest') := by
                    simp [NodeVals, hn]
                  have hmapdrop : List.map (fun x => x.val) (arr.val.drop (idx:Nat))
                      = expected.val :: List.map (fun x => x.val) (arr.val.drop ((idx:Nat)+1)) := by
                    conv_lhs => rw [hdrop]
                    simp
                  rw [hnv] at hvals
                  rw [hmapdrop, hv] at hvals
                  exact (List.cons_inj_right _).mp hvals
                have hlen2 : (m :: rest').length + ((idx:Nat)+1) = arr.val.length := by
                  simp only [List.length_cons] at hlen_eq ⊢; omega
                rcases hchild_choice with hml | hmr
                · subst hml
                  exact Or.inl (hleft.mpr ⟨m :: rest', hrp2, hlen2, hvalstail⟩)
                · subst hmr
                  rcases valid_from_ok arr left i2 hlt2 hc with hLO | hLO
                  · exact Or.inl hLO
                  · exact Or.inr ⟨hLO, hright.mpr ⟨m :: rest', hrp2, hlen2, hvalstail⟩⟩
      case Node.inr =>
        rw [if_pos (by simp [hv] : (v != expected) = true)]
        constructor
        · intro h
          simp at h
        · rintro ⟨ns, hrp, hlen_eq, hvals⟩
          cases ns with
          | nil => exact absurd hrp (by simp [IsRootLeafPath])
          | cons n rest =>
            cases rest with
            | nil =>
              have hn : n = Tree.Node v left right := hrp.1
              have hnv : NodeVals (n :: []) = v.val :: ([] : List Int) := by
                simp [NodeVals, hn]
              rw [hnv, hdrop] at hvals
              have hh := congrArg List.head? hvals
              simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hh
              exact absurd hh hv
            | cons m rest' =>
              have hn : n = Tree.Node v left right := hrp.1
              have hnv : NodeVals (n :: m :: rest') = v.val :: NodeVals (m :: rest') := by
                simp [NodeVals, hn]
              rw [hnv, hdrop] at hvals
              have hh := congrArg List.head? hvals
              simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hh
              exact absurd hh hv

  end IsValidSequenceHelpers

  /-- Whenever `is_valid_sequence(root, arr)` returns a result `r`, `r = true` if and only if there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`. That is, there exists a sequence of nodes `n_0, n_1, ..., n_{k-1}` such that `k = len(arr)`, `n_0 = root`, `n_{k-1}` is a leaf (i.e., `n_{k-1} = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v`), for each `i` with `0 <= i < k-1`, `n_{i+1}` is a child of `n_i` (either the left or the right child), and for each `i` with `0 <= i < k`, the value of `n_i` equals `arr[i]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_1 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔
          ∃ ns : List Tree,
            IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
              NodeVals ns = arr.val.map (fun x => x.val)) := by
    intro r hr
    have h5000 : (5000 : Nat) ≤ Std.UScalar.cMax Std.UScalarTy.Usize :=
      Nat.le_of_ble_eq_true rfl
    have hc : arr.val.length ≤ Std.UScalar.cMax Std.UScalarTy.Usize := by omega
    -- `0#usize` as a `Std.Usize` with zero value
    have hzero : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    -- length is nonzero so `is_valid_sequence` reduces to `valid_from root arr 0`
    have hlenne : ¬ (Slice.len arr = (0#usize : Std.Usize)) := by
      intro hcontra
      have hv : (Slice.len arr).val = ((0#usize : Std.Usize) : Nat) :=
        congrArg Std.UScalar.val hcontra
      have hlen : (Slice.len arr).val = arr.val.length := rfl
      omega
    have hiff := IsValidSequenceHelpers.valid_from_iff arr root (0#usize)
      (by rw [hzero]; exact hlen) hc
    -- connect `is_valid_sequence` with `valid_from`
    have hseq : is_valid_sequence root arr = valid_from root arr (0#usize) := by
      unfold is_valid_sequence
      rw [if_neg hlenne]
    rw [hseq] at hr
    -- relate `r = true` with the `= ok true` characterization
    have key : (valid_from root arr (0#usize) = ok true) ↔ r = true := by
      rw [hr]
      constructor
      · intro h
        have : r = true := by
          simp only [Result.ok.injEq] at h; exact h
        exact this
      · intro h; rw [h]
    -- simplify the `idx = 0` conditions in the characterization
    have hiff' := hiff
    rw [hzero] at hiff'
    simp only [Nat.cast_zero, List.drop_zero, Nat.add_zero] at hiff'
    rw [← key, ← hiff']

  theorem spec_1_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔
            ∃ ns : List Tree,
              IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
                NodeVals ns = arr.val.map (fun x => x.val))) := by
    sorry

  /-- For every tree `root` and every slice `arr` satisfying the preconditions, `is_valid_sequence(root, arr)` returns a result (i.e., it does not fail with overflow, out-of-bounds, or panic).
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_2 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root) :
      ∃ r, is_valid_sequence root arr = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root), ∃ r, is_valid_sequence root arr = ok r) := by
    sorry

  /-- If `root = Tree.Null`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Null`. -/
  theorem spec_3 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hroot : root = Tree.Null) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hroot : root = Tree.Null), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `root` is a single leaf node with value `v`, then `is_valid_sequence(root, arr)` returns `true` if and only if `len(arr) = 1` and `arr[0] = v`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v` with `0 <= v <= 9`. -/
  theorem spec_4 (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v Tree.Null Tree.Null) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ arr.val.length = 1 ∧ arr.val.map (fun x => x.val) = [v.val]) := by
    sorry

  theorem spec_4_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v Tree.Null Tree.Null), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ arr.val.length = 1 ∧ arr.val.map (fun x => x.val) = [v.val])) := by
    sorry

  /-- If `len(arr) = 1`, then `is_valid_sequence(root, arr)` returns `true` if and only if `root = Tree.Node(arr[0], Tree.Null, Tree.Null)`. That is, the root itself must be a leaf (no children) and its value must equal `arr[0]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `len(arr) = 1`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_5 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hlen_one : arr.val.length = 1) (htree : AllDigits root) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ root = Tree.Node (arr.val[0]'(by omega)) Tree.Null Tree.Null) := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hlen_one : arr.val.length = 1) (htree : AllDigits root), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ root = Tree.Node (arr.val[0]'(by omega)) Tree.Null Tree.Null)) := by
    sorry

  /-- Let `height(root)` be defined by `height(Tree.Null) = 0` and `height(Tree.Node(_, l, r)) = 1 + max(height(l), height(r))`. If `len(arr) > height(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_6 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hgt : TreeHeight root < arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hgt : TreeHeight root < arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  /-- Let `min_depth(root)` be defined for a non-null tree as follows: if `root = Tree.Node(v, Tree.Null, Tree.Null)`, then `min_depth(root) = 1`; if exactly one child is non-null (say `Tree.Node(v, child, Tree.Null)` or `Tree.Node(v, Tree.Null, child)`), then `min_depth(root) = 1 + min_depth(child)`; if both children are non-null, then `min_depth(root) = 1 + min(min_depth(left), min_depth(right))`. If `len(arr) < min_depth(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root` is not `Tree.Null`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_7 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hne : root ≠ Tree.Null) (htree : AllDigits root)
      (hlt : arr.val.length < MinDepth root) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hne : root ≠ Tree.Null) (htree : AllDigits root)
        (hlt : arr.val.length < MinDepth root), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `arr[0] != v`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, _, _)` for some integer `v` with `0 <= v <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_8 (root : Tree) (arr : Slice Std.I64) (v : Std.I64) (left right : Tree)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v left right)
      (hne : (arr.val[0]'(by omega)).val ≠ v.val) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64) (left right : Tree)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v left right)
        (hne : (arr.val[0]'(by omega)).val ≠ v.val), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If `is_valid_sequence(root, arr)` returns `true`, then there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`. That is, there exists a sequence of nodes `n_0, n_1, ..., n_{k-1}` such that `k = len(arr)`, `n_0 = root`, `n_{k-1}` is a leaf, for each `i` with `0 <= i < k-1`, `n_{i+1}` is a child of `n_i`, and for each `i` with `0 <= i < k`, the value of `n_i` equals `arr[i]`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_9 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hok : is_valid_sequence root arr = ok true) :
      ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val) := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hok : is_valid_sequence root arr = ok true), ∃ ns : List Tree,
          IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
            NodeVals ns = arr.val.map (fun x => x.val)) := by
    sorry

  /-- Under the precondition that `root` is non-null and every node has at most one child, the tree has exactly one root-to-leaf path. Let that path's value sequence be `seq` (a list of length `k`, where `k` is the number of nodes on the path). Then `is_valid_sequence(root, arr)` returns `true` if and only if `arr` equals `seq` (i.e., `len(arr) = k` and for all `i` with `0 <= i < k`, `arr[i] = seq[i]`).
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive; `root != Tree.Null`; every node in `root` has at most one child (i.e., for every node `Tree.Node(_, l, r)`, either `l = Tree.Null` or `r = Tree.Null`). -/
  theorem spec_10 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hne : root ≠ Tree.Null) (hone : AtMostOneChild root) :
      ∃ seq : List Int,
        (∃ ns : List Tree, IsRootLeafPath root ns ∧ NodeVals ns = seq) ∧
          (∀ ns : List Tree, IsRootLeafPath root ns → NodeVals ns = seq) ∧
            ∀ r, is_valid_sequence root arr = ok r →
              (r = true ↔ arr.val.map (fun x => x.val) = seq) := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hne : root ≠ Tree.Null) (hone : AtMostOneChild root), ∃ seq : List Int,
          (∃ ns : List Tree, IsRootLeafPath root ns ∧ NodeVals ns = seq) ∧
            (∀ ns : List Tree, IsRootLeafPath root ns → NodeVals ns = seq) ∧
              ∀ r, is_valid_sequence root arr = ok r →
                (r = true ↔ arr.val.map (fun x => x.val) = seq)) := by
    sorry

  /-- If there is no root-to-leaf path in `root` of length exactly `len(arr)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_11 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hnone : ¬ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hnone : ¬ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  /-- Under the precondition that all node values and all elements of `arr` are equal to the same digit `v`, `is_valid_sequence(root, arr)` returns `true` if and only if there exists a root-to-leaf path in `root` of length `len(arr)`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; there exists an integer `v` with `0 <= v <= 9` such that every node in `root` has value `v` and every element of `arr` equals `v`. -/
  theorem spec_12 (root : Tree) (arr : Slice Std.I64) (v : Int)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (hv0 : 0 ≤ v) (hv9 : v ≤ 9) (htree : AllNodesEq v root)
      (harr : ∀ (i : Nat) (h : i < arr.val.length), (arr.val[i]'h).val = v) :
      ∀ r, is_valid_sequence root arr = ok r →
        (r = true ↔ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length) := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Int)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (hv0 : 0 ≤ v) (hv9 : v ≤ 9) (htree : AllNodesEq v root)
        (harr : ∀ (i : Nat) (h : i < arr.val.length), (arr.val[i]'h).val = v), ∀ r, is_valid_sequence root arr = ok r →
          (r = true ↔ ∃ ns : List Tree, IsRootLeafPath root ns ∧ ns.length = arr.val.length)) := by
    sorry

  /-- If `root` is a leaf and `len(arr) > 1`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; `root = Tree.Node(v, Tree.Null, Tree.Null)` for some integer `v` with `0 <= v <= 9`; `len(arr) > 1`. -/
  theorem spec_13 (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
      (hroot : root = Tree.Node v Tree.Null Tree.Null) (hgt : 1 < arr.val.length) :
      is_valid_sequence root arr = ok false := by
    sorry

  theorem spec_13_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64) (v : Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (hv0 : 0 ≤ v.val) (hv9 : v.val ≤ 9)
        (hroot : root = Tree.Node v Tree.Null Tree.Null) (hgt : 1 < arr.val.length), is_valid_sequence root arr = ok false) := by
    sorry

  /-- If there exists a root-to-leaf path in `root` whose sequence of node values equals `arr`, then `is_valid_sequence(root, arr)` returns `true`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_14 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hex : ∃ ns : List Tree,
        IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
          NodeVals ns = arr.val.map (fun x => x.val)) :
      is_valid_sequence root arr = ok true := by
    sorry

  theorem spec_14_neg :
      ¬ (∀ (root : Tree) (arr : Slice Std.I64)
        (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
        (harr : ArrDigits arr) (htree : AllDigits root)
        (hex : ∃ ns : List Tree,
          IsRootLeafPath root ns ∧ ns.length = arr.val.length ∧
            NodeVals ns = arr.val.map (fun x => x.val)), is_valid_sequence root arr = ok true) := by
    sorry

  end AegisSpec.IsValidSequence
