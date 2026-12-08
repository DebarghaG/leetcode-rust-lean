import Aegis.FindContentChildren.Code.Funs

/-
Proof of `spec_3` (assign-cookies).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.FindContentChildren.Code.Total

/-!
Totality lemmas for `find_content_children`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error Aegis.FindContentChildren

namespace Aegis.FindContentChildren

/-- In-range index of a slice returns the element. -/
theorem index_usize_ok {α : Type} (g : Slice α) (i : Std.Usize) (h : i < Slice.len g) :
    Slice.index_usize g i = ok (g[i]) := by
  unfold Slice.index_usize
  rw [show g[i]? = some g[i] from List.getElem?_eq_getElem (by exact h)]

/-- In-range index of a vector returns the element. -/
theorem vec_index_ok (T : Type) (cookies : alloc.vec.Vec T) (i : Std.Usize)
    (h : i < alloc.vec.Vec.len cookies) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) cookies i
      = ok (cookies[i]) := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.index
  show cookies.slice.index_usize i = ok (cookies.slice[i])
  unfold Slice.index_usize
  rw [show cookies.slice[i]? = some cookies.slice[i] from List.getElem?_eq_getElem (by exact h)]

/-- In-range push of an element succeeds when the vector is not too large. -/
theorem push_ok' (v : alloc.vec.Vec Std.I64) (x : Std.I64)
    (h : (v.val.length : Nat) + 1 ≤ Usize.max) :
    ∃ w, v.push x = ok w := by
  unfold alloc.vec.Vec.push
  have hlen : (v.val.concat x).length ≤ Usize.max := by
    simp only [List.length_concat]
    omega
  refine ⟨alloc.vec.Vec.from (v.val.concat x) hlen, ?_⟩
  simp only
  rw [dif_pos]
  show (decide ((v.val.length + 1) ≤ U32.max) || decide ((v.val.length + 1) ≤ Usize.max)) = true
  rw [Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  exact Or.inr h

/-- The successor value of `i + 1#usize` unwraps to `(i : Nat) + 1` when bounded. -/
theorem succ_usize_exists (i : Std.Usize) (hn : (i:Nat) + 1 < 2^16) :
    ∃ v : UScalar UScalarTy.Usize,
      ((i + 1#usize : Result (UScalar UScalarTy.Usize))) = ok v ∧
      ((v : Nat)) = (i:Nat) + 1 := by
  have hbits : 16 ≤ UScalarTy.Usize.numBits := by
    show 16 ≤ System.Platform.numBits
    exact System.Platform.sixteen_le_numBits
  have hlt : (i:Nat) + 1 < 2 ^ UScalarTy.Usize.numBits := by
    calc (i:Nat) + 1 < 2^16 := hn
      _ ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hbits
  refine ⟨UScalar.ofNatCore ((i:Nat)+1) hlt, ?_, rfl⟩
  show UScalar.add (↑i) (↑(1#usize)) = ok _
  have hval : UScalar.add (↑i) (↑(1#usize))
      = UScalar.tryMk UScalarTy.Usize ((i:Nat)+1) := rfl
  rw [hval]
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dif_pos]
  · rfl
  · simp only [decide_eq_true_eq]; exact hlt

/-- Length of the list underlying a `from`-built vector. -/
theorem fromList_toList_length {α : Type} (l : List α) :
    (Data.ListN.ListN.fromList l).toList.length = l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, List.length_cons]
    rw [ih]

/-- Push of an element succeeds producing the explicit `from`-built vector. -/
theorem push_eq_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlen : (v.val.concat x).length ≤ Usize.max) :
    v.push x = ok (alloc.vec.Vec.from (v.val.concat x) hlen) := by
  unfold alloc.vec.Vec.push
  simp only
  rw [dif_pos]
  simp only [List.length_concat] at hlen ⊢
  rw [Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  exact Or.inr hlen

/-- The length of a push result. -/
theorem push_length {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlen : (v.val.concat x).length ≤ Usize.max) :
    (alloc.vec.Vec.from (v.val.concat x) hlen).val.length = v.val.length + 1 := by
  show (Data.ListN.ListN.fromList (v.val.concat x)).toList.length = v.val.length + 1
  rw [fromList_toList_length, List.length_concat]

/-- `find_content_children_loop0` returns `ok` for inputs with bounded size. -/
theorem loop0_ok (g : Slice Std.I64) (hg_len : (Slice.len g : Nat) ≤ 30000) :
    ∀ (greeds : alloc.vec.Vec Std.I64) (i : Std.Usize),
      ((greeds.val.length : Nat) + ((Slice.len g : Nat) - (i : Nat)) ≤ Usize.max) →
      ∃ res, find_content_children_loop0 g greeds i = ok res ∧
        (res.val.length : Nat) = (greeds.val.length : Nat) + ((Slice.len g : Nat) - (i : Nat)) := by
  have key : ∀ n : Nat, ∀ (i : Std.Usize),
      (((Slice.len g : Nat) - (i : Nat)) ≤ n) → ∀ greeds,
        ((greeds.val.length : Nat) + ((Slice.len g : Nat) - (i : Nat)) ≤ Usize.max) →
        ∃ res, find_content_children_loop0 g greeds i = ok res ∧
          (res.val.length : Nat) = (greeds.val.length : Nat) + ((Slice.len g : Nat) - (i : Nat)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hdist greeds hbound
      by_cases hlt : i < Slice.len g
      · -- recurse: the body reduces to a single recursive step
        have hi : (i : Nat) < (Slice.len g : Nat) := hlt
        have hconcatlen : (greeds.val.concat (g[i])).length = greeds.val.length + 1 := by
          simp only [List.length_concat]
        have hconcatbound : (greeds.val.concat (g[i])).length ≤ Usize.max := by
          rw [hconcatlen]; omega
        set greeds' := alloc.vec.Vec.from (greeds.val.concat (g[i])) hconcatbound with hgdef
        have hpush : greeds.push (g[i]) = ok greeds' := push_eq_ok greeds (g[i]) hconcatbound
        have hgrem : (greeds'.val.length : Nat) = (greeds.val.length : Nat) + 1 :=
          push_length greeds (g[i]) hconcatbound
        obtain ⟨succ_val, hsucc, hsucc_nat⟩ :=
          succ_usize_exists i (by omega)
        have bodyred : find_content_children_loop0.body g greeds i
            = ok (cont (greeds', succ_val)) := by
          unfold find_content_children_loop0.body
          simp only [hlt, ite_true]
          rw [index_usize_ok g i hlt]
          simp only [bind_ok]
          rw [hpush, hsucc]
          simp only [bind_ok]
        have step : find_content_children_loop0 g greeds i
            = find_content_children_loop0 g greeds' succ_val := by
          rw [find_content_children_loop0, loop.eq_1]
          dsimp only
          rw [bodyred]
          simp only [bind_ok]
          rfl
        rw [step]
        obtain ⟨res, hres, hlen⟩ := ih ((Slice.len g : Nat) - (succ_val : Nat))
          (by have : (succ_val : Nat) = (i : Nat) + 1 := hsucc_nat; omega)
          succ_val le_rfl greeds' (by rw [hgrem]; omega)
        refine ⟨res, hres, ?_⟩
        -- length preserved : greeds'.length + (len g - succ_val) = greeds.length + (len g - i)
        rw [hlen, hgrem, hsucc_nat]
        omega
      · -- terminates immediately
        refine ⟨greeds, ?_, ?_⟩
        · rw [find_content_children_loop0, loop.eq_1]
          unfold find_content_children_loop0.body
          simp only [hlt, ite_false, bind_ok]
        · have hge : (Slice.len g : Nat) ≤ (i : Nat) := by
            have : ¬ ((i : Nat) < (Slice.len g : Nat)) := fun h => hlt (by exact_mod_cast h)
            omega
          show (greeds.val.length : Nat) = (greeds.val.length : Nat) + ((Slice.len g : Nat) - (i : Nat))
          omega
  intro greeds i hbound
  exact key ((Slice.len g : Nat) - (i : Nat)) i le_rfl greeds hbound

/-- Length lemma for `find_content_children_loop0` from a fresh vector. -/
theorem loop0_ok_length (g : Slice Std.I64) (hg_len : (Slice.len g : Nat) ≤ 30000) :
    ∃ res, find_content_children_loop0 g (alloc.vec.Vec.new Std.I64) 0#usize = ok res ∧
      (res.val.length : Nat) = (g.val.length : Nat) := by
  have hbound : ((alloc.vec.Vec.new Std.I64).val.length : Nat)
      + ((Slice.len g : Nat) - ((0#usize : Std.Usize) : Nat)) ≤ Usize.max := by
    have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    rw [h0, Nat.sub_zero]
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    rw [hnew]
    have hmax : (30000 : Nat) ≤ Usize.max := by
      have hdef : Usize.max = 2 ^ Usize.numBits - 1 := Usize.max_def
      have hb : 32 ≤ Usize.numBits := by
        rw [Usize.numBits_eq]; exact System.Platform.le_numBits
      have hpow : (2:ℕ)^32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
      have h32 : (30000 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
      omega
    omega
  obtain ⟨res, hres, hlen⟩ := loop0_ok g hg_len (alloc.vec.Vec.new Std.I64) 0#usize hbound
  refine ⟨res, hres, ?_⟩
  rw [hlen]
  have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
  have hlenG : ((Slice.len g : Std.Usize) : Nat) = (g.val.length : Nat) := rfl
  have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  rw [hnew, h0, Nat.zero_add, hlenG, Nat.sub_zero]

/-- `find_content_children_loop1` returns `ok` for inputs with bounded size. -/
theorem loop1_ok (s : Slice Std.I64) (hs_len : (Slice.len s : Nat) ≤ 30000) :
    ∀ (cookies : alloc.vec.Vec Std.I64) (j : Std.Usize),
      ((cookies.val.length : Nat) + ((Slice.len s : Nat) - (j : Nat)) ≤ Usize.max) →
      ∃ res, find_content_children_loop1 s cookies j = ok res ∧
        (res.val.length : Nat) = (cookies.val.length : Nat) + ((Slice.len s : Nat) - (j : Nat)) := by
  have key : ∀ n : Nat, ∀ (j : Std.Usize),
      (((Slice.len s : Nat) - (j : Nat)) ≤ n) → ∀ cookies,
        ((cookies.val.length : Nat) + ((Slice.len s : Nat) - (j : Nat)) ≤ Usize.max) →
        ∃ res, find_content_children_loop1 s cookies j = ok res ∧
          (res.val.length : Nat) = (cookies.val.length : Nat) + ((Slice.len s : Nat) - (j : Nat)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hdist cookies hbound
      by_cases hlt : j < Slice.len s
      · have hi : (j : Nat) < (Slice.len s : Nat) := hlt
        have hconcatlen : (cookies.val.concat (s[j])).length = cookies.val.length + 1 := by
          simp only [List.length_concat]
        have hconcatbound : (cookies.val.concat (s[j])).length ≤ Usize.max := by
          rw [hconcatlen]; omega
        set cookies' := alloc.vec.Vec.from (cookies.val.concat (s[j])) hconcatbound
          with hgdef
        have hpush : cookies.push (s[j]) = ok cookies' := push_eq_ok cookies (s[j]) hconcatbound
        have hgrem : (cookies'.val.length : Nat) = (cookies.val.length : Nat) + 1 :=
          push_length cookies (s[j]) hconcatbound
        obtain ⟨succ_val, hsucc, hsucc_nat⟩ :=
          succ_usize_exists j (by omega)
        have bodyred : find_content_children_loop1.body s cookies j
            = ok (cont (cookies', succ_val)) := by
          unfold find_content_children_loop1.body
          simp only [hlt, ite_true]
          rw [index_usize_ok s j hlt]
          simp only [bind_ok]
          rw [hpush, hsucc]
          simp only [bind_ok]
        have step : find_content_children_loop1 s cookies j
            = find_content_children_loop1 s cookies' succ_val := by
          rw [find_content_children_loop1, loop.eq_1]
          dsimp only
          rw [bodyred]
          simp only [bind_ok]
          rfl
        rw [step]
        obtain ⟨res, hres, hlen⟩ := ih ((Slice.len s : Nat) - (succ_val : Nat))
          (by have : (succ_val : Nat) = (j : Nat) + 1 := hsucc_nat; omega)
          succ_val le_rfl cookies' (by rw [hgrem]; omega)
        refine ⟨res, hres, ?_⟩
        rw [hlen, hgrem, hsucc_nat]
        omega
      · refine ⟨cookies, ?_, ?_⟩
        · rw [find_content_children_loop1, loop.eq_1]
          unfold find_content_children_loop1.body
          simp only [hlt, ite_false, bind_ok]
        · have hge : (Slice.len s : Nat) ≤ (j : Nat) := by
            have : ¬ ((j : Nat) < (Slice.len s : Nat)) := fun h => hlt (by exact_mod_cast h)
            omega
          show (cookies.val.length : Nat) = (cookies.val.length : Nat) + ((Slice.len s : Nat) - (j : Nat))
          omega
  intro cookies j hbound
  exact key ((Slice.len s : Nat) - (j : Nat)) j le_rfl cookies hbound

/-- Length lemma for `find_content_children_loop1` from a fresh vector. -/
theorem loop1_ok_length (s : Slice Std.I64) (hs_len : (Slice.len s : Nat) ≤ 30000) :
    ∃ res, find_content_children_loop1 s (alloc.vec.Vec.new Std.I64) 0#usize = ok res ∧
      (res.val.length : Nat) = (s.val.length : Nat) := by
  have hbound : ((alloc.vec.Vec.new Std.I64).val.length : Nat)
      + ((Slice.len s : Nat) - ((0#usize : Std.Usize) : Nat)) ≤ Usize.max := by
    have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
    rw [h0, Nat.sub_zero]
    have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
    rw [hnew]
    have hmax : (30000 : Nat) ≤ Usize.max := by
      have hdef : Usize.max = 2 ^ Usize.numBits - 1 := Usize.max_def
      have hb : 32 ≤ Usize.numBits := by
        rw [Usize.numBits_eq]; exact System.Platform.le_numBits
      have hpow : (2:ℕ)^32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
      have h32 : (30000 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
      omega
    omega
  obtain ⟨res, hres, hlen⟩ := loop1_ok s hs_len (alloc.vec.Vec.new Std.I64) 0#usize hbound
  refine ⟨res, hres, ?_⟩
  rw [hlen]
  have hnew : (alloc.vec.Vec.new Std.I64).val.length = 0 := rfl
  have hlenS : ((Slice.len s : Std.Usize) : Nat) = (s.val.length : Nat) := rfl
  have h0 : ((0#usize : Std.Usize) : Nat) = 0 := rfl
  rw [hnew, h0, Nat.zero_add, hlenS, Nat.sub_zero]

/-- A successor in `Result (IScalar I64)` succeeds when the value stays in range. -/
theorem i64_succ_exists (content : Std.I64) (h0 : (0 : ℤ) ≤ (content : ℤ))
    (h : ((content : ℤ) + 1 < 2 ^ 63)) :
    ∃ c1 : Std.I64, (content + 1#i64 : Result (IScalar IScalarTy.I64)) = ok c1 ∧
      ((c1 : ℤ)) = (content : ℤ) + 1 := by
  unfold HAdd.hAdd instHAddIScalarResult IScalar.add IScalar.tryMk IScalar.tryMkOpt
  dsimp only
  rw [dif_pos]
  · exact ⟨_, rfl, IScalar.ofInt_val_eq _⟩
  · simp only [decide_eq_true_eq]
    have hb : IScalarTy.I64.numBits = 64 := rfl
    rw [hb]
    norm_num
    refine ⟨?_, ?_⟩
    · nlinarith [h0]
    · nlinarith [h]

/-- `find_content_children_loop2` returns `ok` for inputs with bounded size. -/
theorem loop2_ok (greeds : alloc.vec.Vec Std.I64) (cookies : alloc.vec.Vec Std.I64)
    (hg_len : (greeds.val.length : Nat) ≤ 30000) (hc_len : (cookies.val.length : Nat) ≤ 30000) :
    ∀ (child cookie : Std.Usize) (content : Std.I64),
      ((child : Nat) ≤ (greeds.val.length : Nat)) →
      ((cookie : Nat) ≤ (cookies.val.length : Nat)) →
      (0 : ℤ) ≤ (content : ℤ) → ((content : ℤ) ≤ (child : ℤ)) →
      ((content : ℤ) ≤ (cookie : ℤ)) →
      ∃ res, find_content_children_loop2 greeds cookies child cookie content = ok res := by
  have key : ∀ n : Nat, ∀ (child cookie : Std.Usize) (content : Std.I64),
      (((greeds.val.length : Nat) - (child : Nat)) + ((cookies.val.length : Nat) - (cookie : Nat)) ≤ n) →
      ((child : Nat) ≤ (greeds.val.length : Nat)) →
      ((cookie : Nat) ≤ (cookies.val.length : Nat)) →
      (0 : ℤ) ≤ (content : ℤ) → ((content : ℤ) ≤ (child : ℤ)) →
      ((content : ℤ) ≤ (cookie : ℤ)) →
      ∃ res, find_content_children_loop2 greeds cookies child cookie content = ok res := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro child cookie content hdist hch hco hcont0 hchild hcookie
      have hcont1 : (content : ℤ) + 2 < 2 ^ 63 := by
        have hcl : ((child : Nat) : ℤ) ≤ 30000 := by
          have : (child : Nat) ≤ 30000 := le_trans hch hg_len
          exact_mod_cast this
        have hcc : ((cookie : Nat) : ℤ) ≤ 30000 := by
          have : (cookie : Nat) ≤ 30000 := le_trans hco hc_len
          exact_mod_cast this
        have h0 : (0 : ℤ) ≤ (content : ℤ) := hcont0
        have hcd : (content : ℤ) ≤ (child : ℤ) := hchild
        have hck : (content : ℤ) ≤ (cookie : ℤ) := hcookie
        have : (content : ℤ) ≤ 30000 := by linarith
        nlinarith
      by_cases hc : child < alloc.vec.Vec.len greeds
      · by_cases hcc : cookie < alloc.vec.Vec.len cookies
        · -- inner body: compare indices
          have hib : (child : Nat) < (greeds.val.length : Nat) := hc
          have hic : (cookie : Nat) < (cookies.val.length : Nat) := hcc
          -- index results
          have hidx_c := vec_index_ok Std.I64 cookies cookie hcc
          have hidx_g := vec_index_ok Std.I64 greeds child hc
          -- successor existence for child and cookie
          obtain ⟨ch1, hch1, hch1_nat⟩ := succ_usize_exists child (by omega)
          obtain ⟨co1, hco1, hco1_nat⟩ := succ_usize_exists cookie (by omega)
          have hcont1' : (content : ℤ) + 1 < 2 ^ 63 := by linarith
          obtain ⟨ct1, hct1, hct1_val⟩ := i64_succ_exists content hcont0 hcont1'
          by_cases hge : (cookies[cookie] : Std.I64) ≥ (greeds[child] : Std.I64)
          · -- greedy: child+1, cookie+1, content+1
            have bodyred : find_content_children_loop2.body greeds cookies child cookie content
                = ok (cont (ch1, co1, ct1)) := by
              unfold find_content_children_loop2.body
              simp only [hc, hcc, ite_true]
              rw [hidx_c, hidx_g]
              simp only [bind_ok]
              split_ifs with h
              · rw [hch1, hco1, hct1]
                simp only [bind_ok]
              · exact absurd hge h
            have step : find_content_children_loop2 greeds cookies child cookie content
                = find_content_children_loop2 greeds cookies ch1 co1 ct1 := by
              rw [find_content_children_loop2, loop.eq_1]
              dsimp only
              rw [bodyred]
              simp only [bind_ok]
              rfl
            rw [step]
            have hb1 : (ch1 : Nat) ≤ (greeds.val.length : Nat) := by rw [hch1_nat]; omega
            have hb2 : (co1 : Nat) ≤ (cookies.val.length : Nat) := by rw [hco1_nat]; omega
            have hb3 : (0 : ℤ) ≤ (ct1 : ℤ) := by rw [hct1_val]; linarith
            have hb4 : (ct1 : ℤ) ≤ ((ch1 : Nat) : ℤ) := by
              rw [hct1_val]; have h2 : ((ch1 : Nat) : ℤ) = (child : ℤ) + 1 := by exact_mod_cast hch1_nat
              rw [h2]; linarith
            have hb5 : (ct1 : ℤ) ≤ ((co1 : Nat) : ℤ) := by
              rw [hct1_val]; have h2 : ((co1 : Nat) : ℤ) = (cookie : ℤ) + 1 := by exact_mod_cast hco1_nat
              rw [h2]; linarith
            refine ih ((greeds.val.length : Nat) - (ch1 : Nat) + ((cookies.val.length : Nat) - (co1 : Nat))) ?_ ch1 co1 ct1 ?_ ?_ ?_ ?_ ?_ ?_
            · omega
            · omega
            · exact hb1
            · exact hb2
            · exact hb3
            · exact hb4
            · exact hb5
          · -- non-greedy: child, cookie+1, content
            have bodyred : find_content_children_loop2.body greeds cookies child cookie content
                = ok (cont (child, co1, content)) := by
              unfold find_content_children_loop2.body
              simp only [hc, hcc, ite_true]
              rw [hidx_c, hidx_g]
              simp only [bind_ok]
              split_ifs with h
              · exact absurd h hge
              · rw [hco1]
                simp only [bind_ok]
            have step : find_content_children_loop2 greeds cookies child cookie content
                = find_content_children_loop2 greeds cookies child co1 content := by
              rw [find_content_children_loop2, loop.eq_1]
              dsimp only
              rw [bodyred]
              simp only [bind_ok]
              rfl
            rw [step]
            refine ih ((greeds.val.length : Nat) - (child : Nat) + ((cookies.val.length : Nat) - (co1 : Nat))) ?_ child co1 content ?_ ?_ ?_ ?_ ?_ ?_
            · omega
            · omega
            · omega
            · omega
            · exact hcont0
            · exact hchild
            · have h2 : ((co1 : Nat) : ℤ) = (cookie : ℤ) + 1 := by exact_mod_cast hco1_nat
              have : (content : ℤ) ≤ (co1 : ℤ) := by rw [h2]; linarith
              exact this
        · -- cookie not in range: done content
          refine ⟨content, ?_⟩
          rw [find_content_children_loop2, loop.eq_1]
          unfold find_content_children_loop2.body
          simp only [hc, hcc, ite_true, ite_false, bind_ok]
      · -- child not in range: done content
        refine ⟨content, ?_⟩
        rw [find_content_children_loop2, loop.eq_1]
        unfold find_content_children_loop2.body
        simp only [hc, ite_false, bind_ok]
  intro child cookie content hch hco hcont0 hchild hcookie
  exact key ((greeds.val.length : Nat) - (child : Nat) + ((cookies.val.length : Nat) - (cookie : Nat)))
    child cookie content le_rfl hch hco hcont0 hchild hcookie

/-- `sortInsert` with a total comparison succeeds and grows the list by one. -/
theorem sortInsert_ok2 {α : Type} (f : α → α → Ordering) (x : α) :
    ∀ l : List α, ∃ l', (AegisShim.sortInsert (liftFun2 f) x l) = ok l' ∧
      l'.length = l.length + 1 := by
  intro l
  induction l with
  | nil => exact ⟨[x], rfl, rfl⟩
  | cons y ys ih =>
    unfold AegisShim.sortInsert
    simp only [liftFun2, bind_ok]
    by_cases hgt : (f x y == Ordering.gt) = true
    · obtain ⟨r', hr', hr'len⟩ := ih
      refine ⟨y :: r', ?_, ?_⟩
      · rw [if_pos hgt, hr']; simp only [bind_ok]
      · simp only [List.length_cons]; omega
    · refine ⟨x :: y :: ys, ?_, ?_⟩
      · rw [if_neg hgt]
      · simp only [List.length_cons]

/-- `sortList` with a total comparison succeeds and preserves length. -/
theorem sortList_ok2 {α : Type} (f : α → α → Ordering) :
    ∀ l : List α, ∃ l', (AegisShim.sortList (liftFun2 f) l) = ok l' ∧ l'.length = l.length := by
  intro l
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons hd tl ih =>
    obtain ⟨r, hr, hlen⟩ := ih
    obtain ⟨r', hr', hr'len⟩ := sortInsert_ok2 f hd r
    refine ⟨r', ?_, ?_⟩
    · unfold AegisShim.sortList
      rw [hr]; simp only [bind_ok]; rw [hr']
    · show r'.length = (hd :: tl).length
      rw [hr'len, hlen, List.length_cons]

/-- Sorting a slice of bounded length succeeds and preserves length. -/
theorem sort_ok_i64 (s : Slice Std.I64) (hmax : s.val.length ≤ Usize.max) :
    ∃ t : Slice Std.I64, alloc.slice.Slice.sort core.cmp.OrdI64 s = ok t ∧
      t.val.length = s.val.length := by
  obtain ⟨l, hl, hlen⟩ := sortList_ok2 (core.cmp.impls.OrdI64.cmp) s.val
  have hlmax : l.length ≤ Usize.max := by rw [hlen]; exact hmax
  refine ⟨Slice.from l hlmax, ?_, ?_⟩
  · unfold alloc.slice.Slice.sort
    rw [hl]
    simp only [bind_ok]
    rw [dif_pos hlmax]
  · show (Slice.from l hlmax).val.length = s.val.length
    show (Data.ListN.ListN.fromList l).toList.length = s.val.length
    rw [fromList_toList_length]; exact hlen

/-- `30000 ≤ Usize.max`, the maximal addressable index. -/
theorem thirty_thousand_le_max : (30000 : Nat) ≤ Usize.max := by
  have hdef : Usize.max = 2 ^ Usize.numBits - 1 := Usize.max_def
  have hb : 32 ≤ Usize.numBits := by
    rw [Usize.numBits_eq]; exact System.Platform.le_numBits
  have hpow : (2:ℕ)^32 ≤ 2 ^ Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
  have h32 : (30000 : Nat) ≤ 2 ^ 32 - 1 := by norm_num
  omega

/-- **Totality** of `find_content_children`: under the size preconditions the
function always returns `ok`. -/
theorem find_content_children_total (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000) :
    ∃ r, find_content_children g s = ok r := by
  -- loop0 / loop1 produce vectors of length ≤ 30000
  obtain ⟨greeds, hgreeds, hgreeds_len⟩ := loop0_ok_length g hg_len
  obtain ⟨cookies, hcookies, hcookies_len⟩ := loop1_ok_length s hs_len
  have hg30 : (greeds.val.length : Nat) ≤ Usize.max := by
    rw [hgreeds_len]; exact le_trans hg_len thirty_thousand_le_max
  have hc30 : (cookies.val.length : Nat) ≤ Usize.max := by
    rw [hcookies_len]; exact le_trans hs_len thirty_thousand_le_max
  -- length facts about slices
  have hgslice_len : (greeds.slice.val.length : Nat) = (greeds.val.length : Nat) := rfl
  have hhslice_len : (cookies.slice.val.length : Nat) = (cookies.val.length : Nat) := rfl
  -- sort greeds slice
  obtain ⟨s2, hs2eq, hs2len⟩ := sort_ok_i64 greeds.slice (by rw [hgslice_len]; exact hg30)
  -- sort cookies slice
  obtain ⟨s4, hs4eq, hs4len⟩ := sort_ok_i64 cookies.slice (by rw [hhslice_len]; exact hc30)
  -- the back-functions produce vectors whose length equals the slice length
  set back_g := fun s : Slice Std.I64 => (⟨s⟩ : alloc.vec.Vec Std.I64) with hback_g
  set back_c := fun s : Slice Std.I64 => (⟨s⟩ : alloc.vec.Vec Std.I64) with hback_c
  have hbg_len : (back_g s2).val.length = s2.val.length := rfl
  have hbc_len : (back_c s4).val.length = s4.val.length := rfl
  -- bounds on the sorted vectors
  have hg1 : (back_g s2).val.length ≤ 30000 := by
    rw [hbg_len, hs2len, hgslice_len, hgreeds_len]; exact hg_len
  have hc1 : (back_c s4).val.length ≤ 30000 := by
    rw [hbc_len, hs4len, hhslice_len, hcookies_len]; exact hs_len
  -- reduce the whole do-chain
  have hloop2 := loop2_ok (back_g s2) (back_c s4) hg1 hc1
    (0#usize) (0#usize) (0#i64)
    (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨res, hres⟩ := hloop2
  -- now compute the full reduction
  have hchain : find_content_children g s
      = find_content_children_loop2 (⟨s2⟩ : alloc.vec.Vec Std.I64)
          (⟨s4⟩ : alloc.vec.Vec Std.I64) 0#usize 0#usize 0#i64 := by
    unfold find_content_children
    rw [hgreeds, hcookies]
    have hdg : (lift (alloc.vec.Vec.deref_mut greeds) : Result (Slice Std.I64 × _))
        = ok (greeds.slice, fun s => ({ slice := s } : alloc.vec.Vec Std.I64)) := rfl
    have hdc : (lift (alloc.vec.Vec.deref_mut cookies) : Result (Slice Std.I64 × _))
        = ok (cookies.slice, fun s => ({ slice := s } : alloc.vec.Vec Std.I64)) := rfl
    simp only [bind_ok]
    rw [hdg, hdc]
    simp only [bind_ok]
    show (do let s2' ← alloc.slice.Slice.sort core.cmp.OrdI64 greeds.slice; let s4' ← alloc.slice.Slice.sort core.cmp.OrdI64 cookies.slice; find_content_children_loop2 ((fun (s : Slice Std.I64) => ({ slice := s } : alloc.vec.Vec Std.I64)) s2') ((fun (s : Slice Std.I64) => ({ slice := s } : alloc.vec.Vec Std.I64)) s4') 0#usize 0#usize 0#i64) = find_content_children_loop2 (⟨s2⟩ : alloc.vec.Vec Std.I64) (⟨s4⟩ : alloc.vec.Vec Std.I64) 0#usize 0#usize 0#i64
    rw [hs2eq, hs4eq]
    simp only [bind_ok]
  rw [hchain, hres]
  exact ⟨res, rfl⟩

end Aegis.FindContentChildren

end -- Aegis.FindContentChildren.Code.Total

/-!
# Specifications of `Aegis.FindContentChildren.find_content_children`

LeetCode problem `assign-cookies`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.FindContentChildren

open Aegis.FindContentChildren (find_content_children)

def EntriesInRange (l : List Std.I64) : Prop :=
  ∀ (i : Nat) (hi : i < l.length), 1 ≤ (l[i]).val ∧ (l[i]).val ≤ 2147483647

def Feasible (g s : Slice Std.I64) (C : Finset (Fin g.val.length)) : Prop :=
  ∃ f : {i : Fin g.val.length // i ∈ C} → Fin s.val.length,
    Function.Injective f ∧
      ∀ (i : {i : Fin g.val.length // i ∈ C}),
        (g.val[i.1.val]).val ≤ (s.val[(f i).val]).val

def IsMaxFeasibleCard (g s : Slice Std.I64) (r : Int) : Prop :=
  (∃ C : Finset (Fin g.val.length), Feasible g s C ∧ (C.card : Int) = r) ∧
    ∀ C : Finset (Fin g.val.length), Feasible g s C → (C.card : Int) ≤ r

/-- The function returns a result r, and r is the maximum cardinality of a set C subset of {0,...,len(g)-1} for which there exists an injective function f from C to {0,...,len(s)-1} satisfying s[f(i)] >= g[i] for every i in C. The set C may be empty; f assigns each chosen child a distinct cookie large enough for that child.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_1 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧ IsMaxFeasibleCard g s r.val) := by
  sorry

/-- The function returns a result r and 0 <= r <= min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_2 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      0 ≤ r.val ∧ r.val ≤ ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- The function returns some result r; it does not fail for any g and s satisfying the preconditions.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_3 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r := by
  exact Aegis.FindContentChildren.find_content_children_total g s hg_len hs_len

theorem spec_3_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r) := by
  sorry

/-- If len(s) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_4 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hs_empty : s.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- If len(g) = 0, the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_5 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hg_empty : g.val.length = 0), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- If for every i with 0 <= i < len(g) and every j with 0 <= j < len(s), s[j] < g[i], then the function returns r = 0.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(s) > 0, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_6 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = 0 := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hs_pos : 0 < s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hsmall : ∀ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
      (s.val[j]).val < (g.val[i]).val), ∃ r, find_content_children g s = ok r ∧ r.val = 0) := by
  sorry

/-- The function returns r = len(g).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, len(g) <= len(s), for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647 and g[i] <= s[i], and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_7 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val) :
    ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int) := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length) (hlen : g.val.length ≤ s.val.length)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val)
    (hfit : ∀ (i : Nat) (hi : i < g.val.length),
      (g.val[i]).val ≤ (s.val[i]'(by omega)).val), ∃ r, find_content_children g s = ok r ∧ r.val = (g.val.length : Int)) := by
  sorry

/-- If every child has greed factor 1, then the function returns r = min(len(g), len(s)).
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(g) > 0, for every i with 0 <= i < len(g), g[i] = 1, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_8 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg_pos : 0 < g.val.length)
    (hg_one : ∀ (i : Nat) (hi : i < g.val.length), (g.val[i]).val = 1)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = ((min g.val.length s.val.length : Nat) : Int)) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r = r'.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and there is a bijection pi from {0,...,len(g)-1} onto itself such that g'[i] = g[pi(i)] for every i with 0 <= i < len(g). -/
theorem spec_9 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r' := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (π : Equiv.Perm (Fin g.val.length))
    (hπ : ∀ (i : Fin g.val.length), g'.val[i.val]'(by omega) = g.val[(π i).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r = r'.
  Preconditions: Both (g,s) and (g,s') satisfy: len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and there is a bijection pi from {0,...,len(s)-1} onto itself such that s'[j] = s[pi(j)] for every j with 0 <= j < len(s). -/
theorem spec_10 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r' := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (σ : Equiv.Perm (Fin s.val.length))
    (hσ : ∀ (j : Fin s.val.length), s'.val[j.val]'(by omega) = s.val[(σ j).val]), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r = r') := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r' <= r + 1.
  Preconditions: len(g) <= 30000, len(s) <= 30000, len(s') = len(s)+1 <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Moreover, s' is obtained by appending one value v to s: for 0 <= i < len(s), s'[i] = s[i], and s'[len(s)] = v with 1 <= v <= 2147483647. -/
theorem spec_11 (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (g s s' : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_max : s'.val.length ≤ 30000) (hs'_len : s'.val.length = s.val.length + 1)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hprefix : ∀ (i : Nat) (hi : i < s.val.length), s'.val[i]'(by omega) = s.val[i])
    (hlast : s'.val[s.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g,s'), then r <= r'.
  Preconditions: Both (g,s) and (g,s') satisfy len(g) <= 30000, len(s) <= 30000, len(s') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647, and for every j with 0 <= j < len(s'), 1 <= s'[j] <= 2147483647. Also len(s') = len(s) and for every j with 0 <= j < len(s), s'[j] >= s[j]. -/
theorem spec_12 (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val := by
  sorry

theorem spec_12_neg :
    ¬ (∀ (g s s' : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hs'_len_max : s'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) (hs' : EntriesInRange s'.val)
    (hlen : s'.val.length = s.val.length)
    (hge : ∀ (j : Nat) (hj : j < s.val.length), (s'.val[j]'(by omega)).val ≥ (s.val[j]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g s' = ok r' → r.val ≤ r'.val) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r <= r' <= r + 1.
  Preconditions: Both (g,s) and (g',s) satisfy len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g)+1 and there is a value v with 1 <= v <= 2147483647 such that for 0 <= i < len(g), g'[i] = g[i], and g'[len(g)] = v. -/
theorem spec_13 (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1 := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (g g' s : Slice Std.I64) (v : Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000) (hg'_len : g'.val.length = g.val.length + 1)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hprefix : ∀ (i : Nat) (hi : i < g.val.length), g'.val[i]'(by omega) = g.val[i])
    (hlast : g'.val[g.val.length]'(by omega) = v)
    (hv : 1 ≤ v.val ∧ v.val ≤ 2147483647), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r.val ≤ r'.val ∧ r'.val ≤ r.val + 1) := by
  sorry

/-- If the function returns r for (g,s) and r' for (g',s), then r' <= r.
  Preconditions: Both (g,s) and (g',s) satisfy: len(g) <= 30000, len(s) <= 30000, len(g') <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, for every i with 0 <= i < len(g'), 1 <= g'[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. Also len(g') = len(g) and for every i with 0 <= i < len(g), g'[i] >= g[i]. -/
theorem spec_14 (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val) :
    ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (g g' s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg'_len_max : g'.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hg' : EntriesInRange g'.val) (hs : EntriesInRange s.val)
    (hlen : g'.val.length = g.val.length)
    (hge : ∀ (i : Nat) (hi : i < g.val.length), (g'.val[i]'(by omega)).val ≥ (g.val[i]).val), ∀ (r r' : Std.I64), find_content_children g s = ok r →
      find_content_children g' s = ok r' → r'.val ≤ r.val) := by
  sorry

/-- The function returns r = 1 if there exists j with 0 <= j < len(s) and s[j] >= g[0], and returns r = 0 otherwise.
  Preconditions: len(g) = 1, len(s) <= 30000, 1 <= g[0] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_15 (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0) := by
  sorry

theorem spec_15_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length = 1) (hs_len : s.val.length ≤ 30000)
    (hg0 : 1 ≤ (g.val[0]'(by omega)).val ∧ (g.val[0]'(by omega)).val ≤ 2147483647)
    (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (j : Nat) (hj : j < s.val.length),
          (g.val[0]'(by omega)).val ≤ (s.val[j]).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 1 if there exists i with 0 <= i < len(g) and g[i] <= s[0], and returns r = 0 otherwise.
  Preconditions: len(s) = 1, len(g) <= 30000, 1 <= s[0] <= 2147483647, and for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647. -/
theorem spec_16 (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val) :
    ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0) := by
  sorry

theorem spec_16_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hs_len : s.val.length = 1) (hg_len : g.val.length ≤ 30000)
    (hs0 : 1 ≤ (s.val[0]'(by omega)).val ∧ (s.val[0]'(by omega)).val ≤ 2147483647)
    (hg : EntriesInRange g.val), ∃ r, find_content_children g s = ok r ∧
      r.val = (if (∃ (i : Nat) (hi : i < g.val.length),
          (g.val[i]).val ≤ (s.val[0]'(by omega)).val) then (1 : Int) else 0)) := by
  sorry

/-- The function returns r = 0 if and only if there is no pair (i,j) with 0 <= i < len(g), 0 <= j < len(s), and s[j] >= g[i].
  Preconditions: len(g) <= 30000, len(s) <= 30000, for every i with 0 <= i < len(g), 1 <= g[i] <= 2147483647, and for every j with 0 <= j < len(s), 1 <= s[j] <= 2147483647. -/
theorem spec_17 (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val) :
    ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val) := by
  sorry

theorem spec_17_neg :
    ¬ (∀ (g s : Slice Std.I64)
    (hg_len : g.val.length ≤ 30000) (hs_len : s.val.length ≤ 30000)
    (hg : EntriesInRange g.val) (hs : EntriesInRange s.val), ∃ r, find_content_children g s = ok r ∧
      (r.val = 0 ↔ ¬ ∃ (i : Nat) (hi : i < g.val.length) (j : Nat) (hj : j < s.val.length),
        (g.val[i]).val ≤ (s.val[j]).val)) := by
  sorry

end AegisSpec.FindContentChildren
