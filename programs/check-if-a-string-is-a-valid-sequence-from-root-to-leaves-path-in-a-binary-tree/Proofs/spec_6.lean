import Aegis.IsValidSequence.Code.Funs

/-
Proof of `spec_6` (check-if-a-string-is-a-valid-sequence-from-root-to-leaves-path-in-a-binary-tree).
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
    sorry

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

 /-- When the index is within bounds, `index_usize` returns `ok i1` for some value. -/
  theorem index_usize_ok_in_bounds (arr : Slice Std.I64) (idx : Std.Usize)
      (h : idx.val < arr.leng) :
      ∃ i1, Slice.index_usize arr idx = Result.ok i1 := by
    have hlen : (List.length (Slice.val arr)) = arr.leng :=
      Aeneas.Data.ListN.ListN_length arr.list
    have hge : idx.val < (List.length (Slice.val arr)) := by rw [hlen]; exact h
    have hgb : arr[idx]? = some (arr[idx]'hge) := List.getElem?_eq_getElem hge
    unfold Slice.index_usize
    exact ⟨arr[idx]'hge, by rw [hgb]⟩

 /-- The monad-addition `idx + 1#usize` in the `Result` monad equals `ok j` where
    `j.val = idx.val + 1`, provided `idx.val + 1` fits in the scalar type. -/
  theorem hadd_val (idx : Std.Usize)
      (h : idx.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
      ∃ j : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize,
        (idx + 1#usize : Result (Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize))
          = Result.ok j ∧ j.val = idx.val + 1 := by
    set v1 : ℕ := (↑idx : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize).val with hv1
    set v2 : ℕ := ((1#usize : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)).val with hv2
    refine ⟨Aeneas.Std.UScalar.ofNatCore (v1 + v2) ?_, ?_, ?_⟩
    · show v1 + v2 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits
      rw [hv1, hv2]; exact h
    · show Aeneas.Std.UScalar.add (↑idx : Aeneas.Std.UScalar Aeneas.Std.UScalarTy.Usize)
          (↑(1#usize)) = _
      unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
      have hb : Aeneas.Std.UScalar.check_bounds Aeneas.Std.UScalarTy.Usize (v1 + v2) = true := by
        unfold Aeneas.Std.UScalar.check_bounds
        rw [decide_eq_true_eq]
        rw [hv1, hv2]; exact h
      rw [dif_pos hb]
      rfl
    · rfl

/-- `valid_from` always terminates with a boolean value (never diverges or
    fails), provided the index is within the length used for the measure. -/
  theorem valid_from_total (arr : Slice Std.I64) (hlen_max : arr.val.length ≤ 5000) :
      ∀ (n : Nat) (node : Tree) (idx : Std.Usize),
        arr.val.length - idx.val = n →
        ∃ v : Bool, valid_from node arr idx = Result.ok v := by
    intro n
    induction n with
    | zero =>
      intro node idx hn
      refine ⟨false, ?_⟩
      rw [valid_from.eq_def]
      have hge : idx.val ≥ arr.val.length := by omega
      have hlt : idx ≥ arr.len := by
        have : (idx.val : Nat) ≥ (arr.len).val := hge
        exact_mod_cast this
      rw [if_pos hlt]
    | succ m ih =>
      intro node idx hn
      rw [valid_from.eq_def]
      by_cases hge : idx ≥ arr.len
      · rw [if_pos hge]
        exact ⟨false, rfl⟩
      · rw [if_neg hge]
        have hlenval : (arr.len).val = (List.length (Slice.val arr)) := rfl
        have hlength : (List.length (Slice.val arr)) = arr.leng :=
          Aeneas.Data.ListN.ListN_length arr.list
        have hidx : idx.val < arr.leng := by
          have hnn : ¬ (idx.val ≥ arr.len) := fun hc => hge (by exact_mod_cast hc)
          have hlt : (idx.val : Nat) < (arr.len).val := Nat.lt_of_not_ge hnn
          omega
        cases node with
        | Null => exact ⟨false, rfl⟩
        | Node v left right =>
          obtain ⟨i1, hi1⟩ := index_usize_ok_in_bounds arr idx hidx
          simp only [hi1, Aeneas.Std.pure_bind] at *
          by_cases hv : (v != i1) = true
          · rw [if_pos hv]
            exact ⟨false, rfl⟩
          · rw [if_neg hv]
            have hlen_eq : arr.leng = arr.val.length := hlength.symm
            have hnumbits : 32 ≤ UScalarTy.Usize.numBits := by
              show (32 : ℕ) ≤ System.Platform.numBits
              exact System.Platform.le_numBits
            have hbound : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have h1 : idx.val + 1 ≤ arr.val.length := by omega
              have h2 : arr.val.length ≤ 5000 := hlen_max
              have h3 : (5000 : ℕ) < 2 ^ 32 := by norm_num
              calc idx.val + 1 ≤ arr.val.length := h1
                _ ≤ 5000 := h2
                _ < 2 ^ 32 := h3
                _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
            obtain ⟨j, hj_eq, hj_val⟩ := hadd_val idx hbound
            simp only [hj_eq, Aeneas.Std.pure_bind] at *
            by_cases hlast : j = arr.len
            · rw [if_pos hlast]
              cases left with
              | Null =>
                cases right with
                | Null => exact ⟨true, rfl⟩
                | Node _ _ _ => exact ⟨false, rfl⟩
              | Node _ _ _ => exact ⟨false, rfl⟩
            · rw [if_neg hlast]
              -- recurse: both children terminate by IH
              have hmeasureL : arr.val.length - (↑j : Std.Usize).val = m := by
                have hjj : (↑j : Std.Usize).val = j.val := rfl
                rw [hjj, hj_val]; omega
              obtain ⟨vl, hLvl⟩ := ih left (↑j : Std.Usize) hmeasureL
              by_cases hvl : vl = true
              · subst hvl
                refine ⟨true, ?_⟩
                rw [hLvl]
                simp only [Aeneas.Std.pure_bind]
                rfl
              · have hvf : vl = false := Bool.eq_false_iff.mpr hvl
                subst hvf
                obtain ⟨vr, hvr⟩ := ih right (↑j : Std.Usize) hmeasureL
                refine ⟨vr, ?_⟩
                rw [hLvl]
                simp only [Aeneas.Std.pure_bind]
                rw [if_neg (by decide)]
                exact hvr

/-- If `valid_from node arr idx` returns `true`, then the number of nodes on the
    corresponding path is at most the height of `node`:
    `len(arr) - idx ≤ TreeHeight node`. -/
  theorem valid_from_height_bound (arr : Slice Std.I64) (hlen_max : arr.val.length ≤ 5000) :
      ∀ (n : Nat) (node : Tree) (idx : Std.Usize),
        arr.val.length - idx.val = n →
        valid_from node arr idx = Result.ok true →
        arr.val.length - idx.val ≤ TreeHeight node := by
    have ok_false_ne_true : (Result.ok false : Result Bool) ≠ Result.ok true := by
      intro h; simp at h
    intro n
    induction n with
    | zero =>
      intro node idx hn h
      -- measure 0 means idx.val ≥ len; but then valid_from returns false immediately.
      exfalso
      have hge : idx.val ≥ arr.val.length := by omega
      rw [valid_from.eq_def] at h
      by_cases hlt : idx ≥ arr.len
      · rw [if_pos hlt] at h
        exact (ok_false_ne_true h).elim
      · exact absurd hlt (by simpa using hge)
    | succ m ih =>
      intro node idx hn h
      rw [valid_from.eq_def] at h
      by_cases hge : idx ≥ arr.len
      · rw [if_pos hge] at h
        exact (ok_false_ne_true h).elim
      · rw [if_neg hge] at h
        have hlenval : (arr.len).val = (List.length (Slice.val arr)) := rfl
        have hlength : (List.length (Slice.val arr)) = arr.leng :=
          Aeneas.Data.ListN.ListN_length arr.list
        have hidx : idx.val < arr.leng := by
          have hnn : ¬ (idx.val ≥ arr.len) := fun hc => hge (by exact_mod_cast hc)
          have hlt : (idx.val : Nat) < (arr.len).val := Nat.lt_of_not_ge hnn
          omega
        cases node with
        | Null => exact (ok_false_ne_true h).elim
        | Node v left right =>
          obtain ⟨i1, hi1⟩ := index_usize_ok_in_bounds arr idx hidx
          simp only [hi1, Aeneas.Std.pure_bind] at h
          -- now h : (if v != i1 then ok false else (do let i2 ← idx+1; ...)) = ok true
          by_cases hv : (v != i1) = true
          · rw [if_pos hv] at h; exact absurd h (fun hh => ok_false_ne_true hh)
          · rw [if_neg hv] at h
            -- bound: idx.val + 1 < 2 ^ numBits (since idx.val < len ≤ 5000 < 2^32 ≤ 2^numBits)
            have hlen_eq : arr.leng = arr.val.length := hlength.symm
            have hnumbits : 32 ≤ UScalarTy.Usize.numBits := by
              show (32 : ℕ) ≤ System.Platform.numBits
              exact System.Platform.le_numBits
            have hbound : idx.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have h1 : idx.val + 1 ≤ arr.val.length := by omega
              have h2 : arr.val.length ≤ 5000 := hlen_max
              have h3 : (5000 : ℕ) < 2 ^ 32 := by norm_num
              calc idx.val + 1 ≤ arr.val.length := h1
                _ ≤ 5000 := h2
                _ < 2 ^ 32 := h3
                _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
            obtain ⟨j, hj_eq, hj_val⟩ := hadd_val idx hbound
            simp only [hj_eq, Aeneas.Std.pure_bind] at h
            -- now h : (if j = arr.len then (match left...) else (recurse)) = ok true
            by_cases hlast : j = arr.len
            · -- last index: leaf must be both null; height node = 1, measure = 1
              rw [if_pos hlast] at h
              -- measure = 1
              have hlen1 : arr.val.length - idx.val = 1 := by
                have hjlen : j.val = (arr.len).val := by rw [hlast]
                rw [hj_val] at hjlen
                have hl : (arr.len).val = arr.val.length := rfl
                omega
              -- derive left = Null, right = Null from h
              have hleft_null : left = Tree.Null ∧ right = Tree.Null := by
                cases left with
                | Null =>
                  cases right with
                  | Null => exact ⟨rfl, rfl⟩
                  | Node _ _ _ => exact absurd h (fun hh => ok_false_ne_true hh)
                | Node _ _ _ => exact absurd h (fun hh => ok_false_ne_true hh)
              obtain ⟨hl, hr⟩ := hleft_null
              subst hl; subst hr
              -- TreeHeight (Node v Null Null) = 1, measure = 1
              simp only [TreeHeight]
              omega
            · -- recurse
              rw [if_neg hlast] at h
              -- h : (let b ← valid_from left arr ↑j; if b then ok true else valid_from right arr ↑j) = ok true
              -- measure at new index = len - (j.val) = m
              have hmeasure : arr.val.length - (↑j : Std.Usize).val = m := by
                have : (↑j : Std.Usize).val = j.val := rfl
                rw [this, hj_val]; omega
              -- use totalness of the left subtree to write its result as ok b
              obtain ⟨b, hLb⟩ := valid_from_total arr hlen_max m left (↑j : Std.Usize) hmeasure
              rw [hLb] at h
              -- h : (if b then ok true else valid_from right arr ↑j) = ok true
              by_cases hb : b = true
              · subst hb
                -- left subtree returned true; use IH on left
                have hIH : arr.val.length - (↑j : Std.Usize).val ≤ TreeHeight left :=
                  ih left (↑j : Std.Usize) hmeasure hLb
                have hne : TreeHeight (Tree.Node v left right)
                    = 1 + max (TreeHeight left) (TreeHeight right) := rfl
                have hh : TreeHeight left ≤ TreeHeight (Tree.Node v left right) := by
                  rw [hne]; omega
                omega
              · have hbf : b = false := Bool.eq_false_iff.mpr hb
                subst hbf
                -- h : valid_from right arr ↑j = ok true
                have hR : valid_from right arr (↑j : Std.Usize) = Result.ok true := by
                  simpa using h
                have hIH : arr.val.length - (↑j : Std.Usize).val ≤ TreeHeight right :=
                  ih right (↑j : Std.Usize) hmeasure hR
                have hne : TreeHeight (Tree.Node v left right)
                    = 1 + max (TreeHeight left) (TreeHeight right) := rfl
                have hh : TreeHeight right ≤ TreeHeight (Tree.Node v left right) := by
                  rw [hne]; omega
                omega

  /-- Let `height(root)` be defined by `height(Tree.Null) = 0` and `height(Tree.Node(_, l, r)) = 1 + max(height(l), height(r))`. If `len(arr) > height(root)`, then `is_valid_sequence(root, arr)` returns `false`.
    Preconditions: `1 <= len(arr) <= 5000`; for all `i` with `0 <= i < len(arr)`, `0 <= arr[i] <= 9`; for every node in `root`, its value is between `0` and `9` inclusive. -/
  theorem spec_6 (root : Tree) (arr : Slice Std.I64)
      (hlen : 1 ≤ arr.val.length) (hlen_max : arr.val.length ≤ 5000)
      (harr : ArrDigits arr) (htree : AllDigits root)
      (hgt : TreeHeight root < arr.val.length) :
      is_valid_sequence root arr = ok false := by
    rw [is_valid_sequence.eq_def]
    -- `Slice.len arr` definitionally equals `arr.len`; it is nonzero since len ≥ 1.
    have hlen_pos : arr.val.length ≠ 0 := by omega
    have hne0 : (Slice.len arr : Std.Usize) ≠ (0#usize : Std.Usize) := by
      intro hc
      apply hlen_pos
      have h1 : (Slice.len arr).val = (0#usize : Std.Usize).val := by rw [hc]
      have h2 : (0#usize : Std.Usize).val = 0 := rfl
      have h3 : (Slice.len arr).val = arr.val.length := rfl
      omega
    rw [if_neg hne0]
    -- now goal: valid_from root arr 0#usize = ok false
    obtain ⟨v, hv⟩ := valid_from_total arr hlen_max (arr.val.length - (0#usize : Std.Usize).val)
      root 0#usize rfl
    cases v with
    | true =>
      -- contradiction: height bound says len ≤ TreeHeight root
      exfalso
      have hmeasure : arr.val.length - (0#usize : Std.Usize).val = arr.val.length := by
        simp
      have hbound := valid_from_height_bound arr hlen_max (arr.val.length - (0#usize : Std.Usize).val)
        root 0#usize rfl hv
      rw [hmeasure] at hbound
      omega
    | false =>
      exact hv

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
