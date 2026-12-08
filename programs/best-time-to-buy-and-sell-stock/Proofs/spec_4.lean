import Aegis.MaxProfit.Code.Funs

/-
Proof of `spec_4` (best-time-to-buy-and-sell-stock).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.MaxProfit.Invariant

/-!
# Invariant lemmas for `Aegis.MaxProfit.max_profit`

These develop the state invariant of the generated loop so that the final
`best` value returned by `max_profit` is bounded by `max_price - min_price`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open Aegis.MaxProfit

namespace Aegis.MaxProfit.Invariant

/-- Monetary subtraction of two 64-bit integers, when the difference is in
range, computes as an ordinary integer difference. -/
theorem isub_eq (a b : Std.I64)
    (h1 : -2 ^ (64 - 1) ≤ a.val - b.val) (h2 : a.val - b.val < 2 ^ (64 - 1)) :
    (a - b : Result Std.I64) =
      ok (Aeneas.Std.IScalar.ofIntCore (a.val - b.val)
        ⟨h1, h2⟩) := by
  show Aeneas.Std.IScalar.sub a b = _
  unfold Aeneas.Std.IScalar.sub Aeneas.Std.IScalar.tryMk Aeneas.Std.IScalar.tryMkOpt
    Aeneas.Std.IScalar.check_bounds
  have hb : decide (-2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1) ≤ a.val - b.val ∧
      a.val - b.val < 2 ^ (Aeneas.Std.IScalarTy.I64.numBits - 1)) = true := by
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [hb, dif_pos]
  rfl

/-- The successor value of the monadic index increment, when the index is in
range (which always holds under our bounds). -/
theorem usucc_eq (i : Std.Usize)
    (hb : (i.val + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Std.Usize) = ok ⟨i.val + 1, hb⟩ := by
  show Aeneas.Std.UScalar.add i (1#usize) = _
  unfold Aeneas.Std.UScalar.add Aeneas.Std.UScalar.tryMk Aeneas.Std.UScalar.tryMkOpt
    Aeneas.Std.UScalar.check_bounds
  simp only [decide_eq_true_eq]
  have h1 : ((1#usize : Std.Usize) : ℕ) = 1 := rfl
  rw [h1, dif_pos hb]
  rfl

/-- Lower bound on the platform word size. -/
theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  unfold System.Platform.numBits
  obtain ⟨v, hv⟩ := System.Platform.getNumBits ()
  rcases hv with h | h <;> subst h <;> norm_num

/-- The index always stays below the word-size bound, given the length bound. -/
theorem usucc_bound (i : Std.Usize) (hlen_ub : i.val ≤ 100000) :
    (i.val + 1) < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h32 : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := numBits_ge
  calc i.val + 1 ≤ 100001 := by omega
    _ < 2 ^ 32 := by norm_num
    _ ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) h32

/-- Reading a slice element in bounds. -/
theorem slice_index_usize_eq (prices : Slice Std.I64) (i : Std.Usize)
    (h : (i:Nat) < prices.val.length) :
    Slice.index_usize prices i = ok (prices[i]'h) := by
  have key : prices[i]? = some (prices[i]'h) := by
    show (prices.val)[(i:Nat)]? = some (prices.val[i]'h)
    rw [getElem?_pos prices.val (i:Nat) h]
    rfl
  unfold Slice.index_usize
  rw [key]

/-- One iteration of the loop body when `i < n`, low-price case. -/
theorem body_step_lo (prices : Slice Std.I64) (n : Std.Usize) (min_price : Std.I64)
    (best : Std.I64) (i : Std.Usize) (hub : (i:Nat) ≤ 100000)
    (h : i < n) (hiv : (i:Nat) < prices.val.length)
    (hlt : prices[i]'hiv < min_price) :
    max_profit_loop.body prices n min_price best i =
      (ok (ControlFlow.cont
        (prices[i]'hiv, best, ⟨(i:Nat) + 1, usucc_bound i hub⟩)
        : ControlFlow (Std.I64 × Std.I64 × Std.Usize) Std.I64)) := by
  unfold max_profit_loop.body
  rw [if_pos h]
  simp only [slice_index_usize_eq prices i hiv, bind_ok, if_pos hlt]
  rw [usucc_eq i (usucc_bound i hub)]
  simp only [bind_ok]
  rfl

/-- The difference of two bounded 64-bit integers stays in the safe range. -/
theorem diff_in_range (x y : ℤ) (hx0 : 0 ≤ x) (hx1 : x ≤ 10000) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 10000) :
    -9223372036854775808 ≤ x - y ∧ x - y < 9223372036854775808 := by
  constructor <;> omega

/-- The updated `best` value after one high-price iteration. -/
def newBest (prices : Slice Std.I64) (min_price : Std.I64) (i : Std.Usize)
    (hiv : (i:Nat) < prices.val.length)
    (hpb : 0 ≤ (prices[i]'hiv).val ∧ (prices[i]'hiv).val ≤ 10000)
    (hmin_lo : 0 ≤ min_price.val) (hmin_hi : min_price.val ≤ 10000) (best : Std.I64) :
    Std.I64 :=
  let v : Std.I64 := Aeneas.Std.IScalar.ofIntCore ((prices[i]'hiv).val - min_price.val)
    (by
      obtain ⟨hx0, hx1⟩ := hpb
      have hy0 := hmin_lo
      have hy1 := hmin_hi
      have h := diff_in_range (prices[i]'hiv).val min_price.val hx0 hx1 hy0 hy1
      show (-2 ^ (64 - 1) ≤ (prices[i]'hiv).val - min_price.val ∧
        (prices[i]'hiv).val - min_price.val < 2 ^ (64 - 1))
      constructor
      · simpa using h.1
      · simpa using h.2)
  if v > best then v else best

/-- One iteration of the loop body when `i < n`, high-price case. -/
theorem body_step_hi (prices : Slice Std.I64) (n : Std.Usize) (min_price : Std.I64)
    (best : Std.I64) (i : Std.Usize) (hub : (i:Nat) ≤ 100000)
    (h : i < n) (hiv : (i:Nat) < prices.val.length)
    (hge : ¬ prices[i]'hiv < min_price)
    (hpb : 0 ≤ (prices[i]'hiv).val ∧ (prices[i]'hiv).val ≤ 10000)
    (hmin_lo : 0 ≤ min_price.val) (hmin_hi : min_price.val ≤ 10000) :
    max_profit_loop.body prices n min_price best i =
      (ok (ControlFlow.cont
        (min_price, newBest prices min_price i hiv hpb hmin_lo hmin_hi best,
         ⟨(i:Nat) + 1, usucc_bound i hub⟩)
        : ControlFlow (Std.I64 × Std.I64 × Std.Usize) Std.I64)) := by
  unfold max_profit_loop.body
  rw [if_pos h]
  simp only [slice_index_usize_eq prices i hiv, bind_ok, if_neg hge]
  have hbound : -2 ^ (64 - 1) ≤ (prices[i]'hiv).val - min_price.val ∧
      (prices[i]'hiv).val - min_price.val < 2 ^ (64 - 1) := by
    obtain ⟨hx0, hx1⟩ := hpb
    have hy0 := hmin_lo
    have hy1 := hmin_hi
    have h := diff_in_range (prices[i]'hiv).val min_price.val hx0 hx1 hy0 hy1
    constructor
    · simpa using h.1
    · simpa using h.2
  rw [isub_eq (prices[i]'hiv) min_price hbound.1 hbound.2]
  simp only [bind_ok]
  rw [usucc_eq i (usucc_bound i hub)]
  simp only [bind_ok]
  simp only [newBest]
  split_ifs <;> simp only [bind_ok] <;> rfl

/-- foldr max dominates every element of its list. -/
theorem foldr_max_ge (l : List Int) (s x : Int) (hx : x ∈ l) :
    x ≤ l.foldr max s := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · show x ≤ max a (List.foldr max s rest)
      exact le_trans (ih hx') (le_max_right _ _)

/-- foldr min is below every element of its list. -/
theorem foldr_min_le (l : List Int) (s x : Int) (hx : x ∈ l) :
    l.foldr min s ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · show List.foldr min s (a :: rest) ≤ x
      simp only [List.foldr_cons]
      exact le_trans (min_le_right a (List.foldr min s rest)) (ih hx')

/-- Unfolding one iteration of the loop. -/
theorem loop_step {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do let r ← body x; match r with
        | cont x => loop body x
        | done x => ok x) := by
  rw [loop]
  rfl

/-- If the body returns `cont`, the loop continues with the new state. -/
theorem loop_step_cont {α β : Type} (body : α → Result (ControlFlow α β))
    (x : α) (cont_val : α)
    (hbody : body x = ok (cont cont_val)) :
    loop body x = loop body cont_val := by
  rw [loop_step body x, hbody]
  simp only [bind_ok]

/-- If the body returns `done`, the loop terminates with the value. -/
theorem loop_step_done {α β : Type} (body : α → Result (ControlFlow α β))
    (x : α) (v : β) (hbody : body x = ok (done v)) :
    loop body x = ok v := by
  rw [loop_step body x, hbody]
  simp only [bind_ok]

/-- Reading a slice element by a natural index that is in bounds. -/
theorem getElem_eq_some (prices : Slice Std.I64) (j : Nat)
    (hj : j < prices.val.length) :
    (prices.val[j]? : Option Std.I64) = some (prices.val[j]'hj) := by
  rw [getElem?_pos prices.val j hj]

/-- From a `some` result we recover the index being in bounds and the value. -/
theorem getElem_some_imp (prices : Slice Std.I64) (j : Nat) (mp : Std.I64)
    (h : (prices.val[j]? : Option Std.I64) = some mp) :
    j < prices.val.length ∧
      ∃ hpr : j < prices.val.length, mp = prices.val[j]'hpr := by
  by_cases hj : j < prices.val.length
  · refine ⟨hj, hj, ?_⟩
    rw [getElem_eq_some prices j hj] at h
    exact Option.some.inj h.symm
  · exfalso
    rw [getElem?_neg prices.val j hj] at h
    simp at h

/-- The integer value of a slice element at a natural index, with `0` when
out of bounds. -/
def eltVal (prices : Slice Std.I64) (k : Nat) : Int :=
  if h : k < prices.val.length then (prices.val[k]'h).val else 0

theorem eltVal_eq (prices : Slice Std.I64) (k : Nat) (h : k < prices.val.length) :
    eltVal prices k = (prices.val[k]'h).val := by
  unfold eltVal; rw [dif_pos h]

/-- The value of `newBest` is either the old `best` value or the pair profit. -/
theorem newBest_val_cases (prices : Slice Std.I64) (min_price : Std.I64) (i : Std.Usize)
    (hiv : (i:Nat) < prices.val.length)
    (hpb : 0 ≤ (prices[i]'hiv).val ∧ (prices[i]'hiv).val ≤ 10000)
    (hmin_lo : 0 ≤ min_price.val) (hmin_hi : min_price.val ≤ 10000) (best : Std.I64) :
    (newBest prices min_price i hiv hpb hmin_lo hmin_hi best).val = best.val ∨
      (newBest prices min_price i hiv hpb hmin_lo hmin_hi best).val =
        (prices[i]'hiv).val - min_price.val := by
  unfold newBest
  simp only []
  split_ifs with h
  · right
    simp only [Aeneas.Std.IScalar.ofInt_val_eq]
  · left
    rfl

/-- `newBest` is always nonnegative when the trade profit is nonnegative. -/
theorem newBest_val_nonneg (prices : Slice Std.I64) (min_price : Std.I64) (i : Std.Usize)
    (hiv : (i:Nat) < prices.val.length)
    (hpb : 0 ≤ (prices[i]'hiv).val ∧ (prices[i]'hiv).val ≤ 10000)
    (hmin_lo : 0 ≤ min_price.val) (hmin_hi : min_price.val ≤ 10000) (best : Std.I64)
    (hbest : 0 ≤ best.val) (hge : min_price.val ≤ (prices[i]'hiv).val) :
    0 ≤ (newBest prices min_price i hiv hpb hmin_lo hmin_hi best).val := by
  rcases newBest_val_cases prices min_price i hiv hpb hmin_lo hmin_hi best with h | h
  · rw [h]; exact hbest
  · rw [h]; omega

/-- Main invariant lemma: the loop terminates with a value bounded by the
price range, provided the invariant holds at the start. -/
theorem loop_bound (prices : Slice Std.I64) (n : Std.Usize)
    (hn : n.val = prices.val.length) (hnub : n.val ≤ 100000)
    (hbnd : ∀ k : Nat, k < n.val → 0 ≤ eltVal prices k ∧ eltVal prices k ≤ 10000) :
    ∀ (m : Nat) (i : Std.Usize) (min_price best : Std.I64),
      n.val - i.val = m → i.val ≤ n.val →
      0 ≤ best.val →
      (∃ j : Nat, j < i.val ∧ (prices.val[j]? : Option Std.I64) = some min_price) →
      (best.val = 0 ∨ ∃ a b : Nat, a < b ∧ b < i.val ∧
        best.val = eltVal prices b - eltVal prices a) →
      ∃ res, max_profit_loop prices n min_price best i = ok res ∧
        (res.val = 0 ∨ ∃ a b : Nat, a < b ∧ b < n.val ∧
          res.val = eltVal prices b - eltVal prices a) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i min_price best hmeas hle hbest hmin hpair
    by_cases hlt : i < n
    · -- step case
      have hi_nv : i.val < n.val := by exact_mod_cast hlt
      have hiv : (i:Nat) < prices.val.length := by rw [← hn]; exact hi_nv
      have hub : (i:Nat) ≤ 100000 := by omega
      -- bounds for the current element and for min_price
      have hpb : 0 ≤ (prices[i]'hiv).val ∧ (prices[i]'hiv).val ≤ 10000 := by
        have := hbnd i.val hi_nv
        rw [eltVal_eq prices i.val hiv] at this
        exact this
      -- min_price is achieved at some index j < i
      obtain ⟨j, hj_lt, hj_eq⟩ := hmin
      obtain ⟨hj_len2, hjpr⟩ := getElem_some_imp prices j min_price hj_eq
      have hj_len : j < prices.val.length := by rw [← hn]; exact lt_trans hj_lt hi_nv
      have hjn : j < n.val := lt_trans hj_lt hi_nv
      have hmin_eq : min_price.val = (prices.val[j]'hj_len).val := by
        obtain ⟨_, heq⟩ := hjpr; rw [← heq]
      have hmin_lo : 0 ≤ min_price.val := by
        have := (hbnd j hjn).1
        rw [eltVal_eq prices j hj_len] at this
        rw [hmin_eq]; exact this
      have hmin_hi : min_price.val ≤ 10000 := by
        have := (hbnd j hjn).2
        rw [eltVal_eq prices j hj_len] at this
        rw [hmin_eq]; exact this
      have hji : j < i.val := hj_lt
      by_cases hpc : prices[i]'hiv < min_price
      · -- low-price case: new min_price is the current element
        have hbody := body_step_lo prices n min_price best i hub hlt hiv hpc
        -- new invariant
        have hI1 : (0 : Int) ≤ best.val := hbest
        have hI3 : ∃ k : Nat, k < (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val ∧
            (prices.val[k]? : Option Std.I64) = some (prices[i]'hiv) := by
          refine ⟨(i:Nat), ?_, ?_⟩
          · show (i:Nat) < (i:Nat) + 1; omega
          · exact getElem_eq_some prices (i:Nat) hiv
        have hI4 : best.val = 0 ∨ ∃ a b : Nat, a < b ∧ b < (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val ∧
            best.val = eltVal prices b - eltVal prices a := by
          rcases hpair with h0 | ⟨a, b, hab, hbi, hbv⟩
          · exact Or.inl h0
          · refine Or.inr ⟨a, b, hab, ?_, hbv⟩
            show b < (i:Nat) + 1; omega
        -- apply IH
        have hval : (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val = (i:Nat) + 1 := rfl
        have hkey : ∀ (N I M : Nat), N - I = M → I < N → N - (I + 1) < M :=
          fun N I M h1 h2 => by omega
        have hmeas' : n.val - (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val < m := by
          rw [hval]; exact hkey n.val i.val m hmeas hi_nv
        obtain ⟨res, hres, hresb⟩ := ih _ hmeas' ⟨(i:Nat) + 1, usucc_bound i hub⟩
          (prices[i]'hiv) best rfl (by rw [hval]; omega) hI1 hI3 hI4
        have hstep : max_profit_loop prices n min_price best i =
            max_profit_loop prices n (prices[i]'hiv) best ⟨(i:Nat) + 1, usucc_bound i hub⟩ :=
          loop_step_cont _ (min_price, best, i) (prices[i]'hiv, best, ⟨(i:Nat) + 1, usucc_bound i hub⟩) hbody
        exact ⟨res, hstep ▸ hres, hresb⟩
      · -- high-price case: min_price unchanged, best may improve
        have hge : min_price.val ≤ (prices[i]'hiv).val := by
          by_contra hc; push_neg at hc; exact hpc (by exact_mod_cast hc)
        have hbody := body_step_hi prices n min_price best i hub hlt hiv (not_lt.mpr hge)
          hpb hmin_lo hmin_hi
        -- new best value
        set nb := newBest prices min_price i hiv hpb hmin_lo hmin_hi best with hnb_def
        have hnbtypes : (nb.val = best.val) ∨ (nb.val = (prices[i]'hiv).val - min_price.val) :=
          newBest_val_cases prices min_price i hiv hpb hmin_lo hmin_hi best
        have hnb_nonneg : (0 : Int) ≤ nb.val :=
          newBest_val_nonneg prices min_price i hiv hpb hmin_lo hmin_hi best hbest hge
        -- pair profit for the new best: either old pair or (j, i)
        have hpair_nb : nb.val = 0 ∨ ∃ a b : Nat, a < b ∧ b < (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val ∧
            nb.val = eltVal prices b - eltVal prices a := by
          rcases hnbtypes with h | h
          · -- unchanged best
            rcases hpair with h0 | ⟨a, b, hab, hbi, hbv⟩
            · exact Or.inl (by rw [h]; exact h0)
            · refine Or.inr ⟨a, b, hab, ?_, by rw [h]; exact hbv⟩
              show b < (i:Nat) + 1; omega
          · -- new trade: buy at j (min_price), sell at i
            refine Or.inr ⟨j, (i:Nat), hji, ?_, ?_⟩
            · show (i:Nat) < (i:Nat) + 1; omega
            · rw [h]
              obtain ⟨_, hjpr3⟩ := hjpr
              have hjval : eltVal prices j = min_price.val := by
                rw [eltVal_eq prices j hj_len, ← hjpr3]
              have hivval : eltVal prices (i:Nat) = (prices[i]'hiv).val := eltVal_eq prices (i:Nat) hiv
              rw [hjval, hivval]
        -- min_price unchanged, so I3 carries over
        have hI3 : ∃ k : Nat, k < (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val ∧
            (prices.val[k]? : Option Std.I64) = some min_price := by
          refine ⟨j, ?_, hj_eq⟩
          show j < (i:Nat) + 1; omega
        have hval : (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val = (i:Nat) + 1 := rfl
        have hkey : ∀ (N I M : Nat), N - I = M → I < N → N - (I + 1) < M :=
          fun N I M h1 h2 => by omega
        have hmeas' : n.val - (⟨(i:Nat) + 1, usucc_bound i hub⟩ : Std.Usize).val < m := by
          rw [hval]; exact hkey n.val i.val m hmeas hi_nv
        obtain ⟨res, hres, hresb⟩ := ih _ hmeas' ⟨(i:Nat) + 1, usucc_bound i hub⟩
          min_price nb rfl (by rw [hval]; omega) hnb_nonneg hI3 hpair_nb
        have hstep : max_profit_loop prices n min_price best i =
            max_profit_loop prices n min_price nb ⟨(i:Nat) + 1, usucc_bound i hub⟩ :=
          loop_step_cont _ (min_price, best, i) (min_price, nb, ⟨(i:Nat) + 1, usucc_bound i hub⟩) hbody
        exact ⟨res, hstep ▸ hres, hresb⟩
    · -- termination case: `i.val = n.val`, loop returns `done best`
      have hi_n : i.val = n.val := by
        have hge : n.val ≤ i.val := by
          by_contra hc
          push_neg at hc
          exact hlt (by exact_mod_cast hc)
        omega
      have hbody : max_profit_loop.body prices n min_price best i = ok (done best) := by
        unfold max_profit_loop.body
        rw [if_neg hlt]
      refine ⟨best, ?_, ?_⟩
      · show max_profit_loop prices n min_price best i = ok best
        unfold max_profit_loop
        exact loop_step_done _ _ best hbody
      · rcases hpair with h0 | ⟨a, b, hab, hbi, hbv⟩
        · exact Or.inl h0
        · exact Or.inr ⟨a, b, hab, by omega, hbv⟩

end Aegis.MaxProfit.Invariant

end -- Aegis.MaxProfit.Invariant

/-!
# Specifications of `Aegis.MaxProfit.max_profit`

LeetCode problem `best-time-to-buy-and-sell-stock`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

  namespace AegisSpec.MaxProfit

  def vals (prices : Slice Std.I64) : List Int := prices.val.map (fun x => x.val)

  def pairProfits : List Int → List Int
    | [] => []
    | a :: rest => rest.map (fun b => b - a) ++ pairProfits rest

  def bestProfit (l : List Int) : Int := (pairProfits l).foldr max 0

  def listMax : List Int → Int
    | [] => 0
    | a :: rest => rest.foldr max a

  def listMin : List Int → Int
    | [] => 0
    | a :: rest => rest.foldr min a

  def hasIncrease (l : List Int) : Prop := ∃ d ∈ pairProfits l, 0 < d

  def NonIncreasing (l : List Int) : Prop := ∀ d ∈ pairProfits l, d ≤ 0

/-- The seed is below any `foldr max`. -/
theorem seed_le_foldr_max : ∀ (l : List Int) (s : Int), s ≤ l.foldr max s := by
  intro l s
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

/-- The seed is above any `foldr min`. -/
theorem seed_ge_foldr_min : ∀ (l : List Int) (s : Int), l.foldr min s ≤ s := by
  intro l s
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact le_trans (min_le_right _ _) ih

 /-- Every element of a list is below its `listMax`. -/
theorem listMax_ge {l : List Int} {x : Int} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    show x ≤ rest.foldr max a
    rcases List.mem_cons.mp hx with rfl | hx'
    · -- x = a: seed is below the fold
      exact seed_le_foldr_max rest x
    · exact List.le_max_of_le' a hx' (le_refl x)

/-- Every element of a list is above its `listMin`. -/
theorem listMin_le {l : List Int} {x : Int} (hx : x ∈ l) : listMin l ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    show rest.foldr min a ≤ x
    rcases List.mem_cons.mp hx with rfl | hx'
    · -- x = a: seed is above the fold
      exact seed_ge_foldr_min rest x
    · exact List.min_le_of_le' a hx' (le_refl x)

  /-- Whenever max_profit(prices) returns a result r, r = max({0} ∪ { prices[j] - prices[i] | 0 <= i < j < len(prices) }), where max is the largest element of the finite set; in particular, if len(prices) = 1 or no pair has prices[j] > prices[i], then r = 0.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_1 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = bestProfit (vals prices) := by
    sorry

  theorem spec_1_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → r.val = bestProfit (vals prices)) := by
    sorry

  /-- The function max_profit(prices) returns a result (an Ok value) for every input satisfying the preconditions; it does not fail, panic, go out of bounds, or overflow.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_2 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∃ r, Aegis.MaxProfit.max_profit prices = ok r := by
    sorry

  theorem spec_2_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∃ r, Aegis.MaxProfit.max_profit prices = ok r) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, 0 <= r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_3 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 ≤ r.val := by
    sorry

  theorem spec_3_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 ≤ r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r <= max_price - min_price, where max_price = max{ prices[i] | 0 <= i < len(prices) } and min_price = min{ prices[i] | 0 <= i < len(prices) }.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_4 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        r.val ≤ listMax (vals prices) - listMin (vals prices) := by
    intro r hr
    -- abbreviations
    set n := Slice.len prices with hn_def
    have hN : n.val = prices.val.length := rfl
    have hnub : n.val ≤ 100000 := by rw [hN]; exact hlen_ub
    -- the loop body bounds, in terms of `eltVal`
    have hbnd : ∀ k : Nat, k < n.val →
        0 ≤ Aegis.MaxProfit.Invariant.eltVal prices k ∧
          Aegis.MaxProfit.Invariant.eltVal prices k ≤ 10000 := by
      intro k hk
      have hk' : k < prices.val.length := by rw [← hN]; exact hk
      have := hbound k hk'
      rw [Aegis.MaxProfit.Invariant.eltVal_eq prices k hk']
      exact this
    -- index 0 is in bounds
    have h0 : (0 : Nat) < prices.val.length := hlen
    have hidx0 : Slice.index_usize prices 0#usize = ok (prices[0]'h0) := by
      apply Aegis.MaxProfit.Invariant.slice_index_usize_eq
    -- `n ≠ 0`
    have hn0 : n ≠ 0#usize := by
      intro hc
      have : n.val = 0 := by rw [hc]; rfl
      rw [hN] at this
      omega
    -- unfold `max_profit` and simplify the bind
    have hmp : Aegis.MaxProfit.max_profit prices =
        Aegis.MaxProfit.max_profit_loop prices n (prices[0]'h0) 0#i64 1#usize := by
      have hfull : Aegis.MaxProfit.max_profit prices =
          (do if n = 0#usize then ok 0#i64 else
              let min_price ← Slice.index_usize prices 0#usize
              Aegis.MaxProfit.max_profit_loop prices n min_price 0#i64 1#usize) := rfl
      rw [hfull, if_neg hn0, hidx0]
      simp only [bind_ok]
    -- apply the invariant lemma
    have hinit_min : ∃ j : Nat, j < (1#usize : Std.Usize).val ∧
        (prices.val[j]? : Option Std.I64) = some (prices[0]'h0) := by
      refine ⟨0, ?_, ?_⟩
      · show (0 : Nat) < (1 : Nat); omega
      · exact Aegis.MaxProfit.Invariant.getElem_eq_some prices 0 h0
    have hinit_pair : (0#i64 : Std.I64).val = 0 ∨
        ∃ a b : Nat, a < b ∧ b < (1#usize : Std.Usize).val ∧
          (0#i64 : Std.I64).val =
            Aegis.MaxProfit.Invariant.eltVal prices b - Aegis.MaxProfit.Invariant.eltVal prices a := by
      exact Or.inl rfl
    obtain ⟨res, hres, hresb⟩ :=
      Aegis.MaxProfit.Invariant.loop_bound prices n hN hnub hbnd
        (n.val - (1#usize : Std.Usize).val) (1#usize : Std.Usize)
        (prices[0]'h0) 0#i64 rfl (by
          show (1 : Nat) ≤ n.val
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega) (by norm_num) hinit_min hinit_pair
    -- rewrite the result through `hmp`
    rw [hmp] at hr
    rw [hres] at hr
    have hr_eq : r = res := by
      simpa using hr.symm
    subst hr_eq
    -- now bound `res.val`
    have hlen_pos : 0 < prices.val.length := hlen
    rcases hresb with h0b | ⟨a, b, hab, hbn, hbv⟩
    · -- result is 0: show 0 ≤ max - min
      have : (0 : Int) ≤ listMax (vals prices) - listMin (vals prices) := by
        -- there is at least one element
        have hmem : (prices[0]'h0).val ∈ vals prices := by
          simp only [vals, List.mem_map]
          exact ⟨prices.val[0]'h0, by simp, rfl⟩
        have hge := listMax_ge hmem
        have hle := listMin_le hmem
        have h0v : (0 : Int) ≤ (prices[0]'h0).val := (hbound 0 h0).1
        omega
      omega
    · -- result is a pair profit: prices[b] - prices[a] ≤ max - min
      have han : a < prices.val.length := by rw [← hN]; omega
      have hbn' : b < prices.val.length := by rw [← hN]; omega
      have hmemA : (prices[a]'han).val ∈ vals prices := by
        simp only [vals, List.mem_map]; exact ⟨prices.val[a]'han, by simp, rfl⟩
      have hmemB : (prices[b]'hbn').val ∈ vals prices := by
        simp only [vals, List.mem_map]; exact ⟨prices.val[b]'hbn', by simp, rfl⟩
      have hmaxA := listMax_ge hmemA
      have hmaxB := listMax_ge hmemB
      have hminA := listMin_le hmemA
      have hminB := listMin_le hmemB
      -- eltVal at a, b equals the actual values
      have hva : Aegis.MaxProfit.Invariant.eltVal prices a = (prices[a]'han).val :=
        Aegis.MaxProfit.Invariant.eltVal_eq prices a han
      have hvb : Aegis.MaxProfit.Invariant.eltVal prices b = (prices[b]'hbn').val :=
        Aegis.MaxProfit.Invariant.eltVal_eq prices b hbn'
      rw [hbv, hva, hvb]
      omega

  theorem spec_4_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          r.val ≤ listMax (vals prices) - listMin (vals prices)) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, for every i and j with 0 <= i < j < len(prices), prices[j] - prices[i] <= r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_5 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
          prices.val[j].val - prices.val[i].val ≤ r.val := by
    sorry

  theorem spec_5_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
            prices.val[j].val - prices.val[i].val ≤ r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r and r > 0, there exist indices i and j with 0 <= i < j < len(prices) such that prices[j] - prices[i] = r.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_6 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 < r.val →
        ∃ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
          prices.val[j].val - prices.val[i].val = r.val := by
    sorry

  theorem spec_6_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r → 0 < r.val →
          ∃ (i j : Nat) (hij : i < j) (hj : j < prices.val.length),
            prices.val[j].val - prices.val[i].val = r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r > 0 if and only if there exist indices i and j with 0 <= i < j < len(prices) such that prices[j] > prices[i].
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_7 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        (0 < r.val ↔ hasIncrease (vals prices)) := by
    sorry

  theorem spec_7_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          (0 < r.val ↔ hasIncrease (vals prices))) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, r = 0 if and only if for all i and j with 0 <= i < j < len(prices), prices[j] <= prices[i].
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_8 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        (r.val = 0 ↔ NonIncreasing (vals prices)) := by
    sorry

  theorem spec_8_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          (r.val = 0 ↔ NonIncreasing (vals prices))) := by
    sorry

  /-- For every such c and q, whenever max_profit(prices) returns r and max_profit(q) returns r', we have r' = r.
    Preconditions: prices is a nonempty slice with 1 <= len(prices) <= 100000 and 0 <= prices[i] <= 10000 for all i. Let c be any integer such that 0 <= prices[i] + c <= 10000 for every i, and let q be the slice of the same length with q[i] = prices[i] + c. -/
  theorem spec_9 (prices q : Slice Std.I64) (c : Int)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
      (hshift_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ prices.val[i].val + c)
      (hshift_hi : ∀ (i : Nat) (hi : i < prices.val.length), prices.val[i].val + c ≤ 10000)
      (hq : vals q = (vals prices).map (fun x => x + c)) :
      ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
        Aegis.MaxProfit.max_profit q = ok r' → r'.val = r.val := by
    sorry

  theorem spec_9_neg :
      ¬ (∀ (prices q : Slice Std.I64) (c : Int)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
        (hshift_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ prices.val[i].val + c)
        (hshift_hi : ∀ (i : Nat) (hi : i < prices.val.length), prices.val[i].val + c ≤ 10000)
        (hq : vals q = (vals prices).map (fun x => x + c)), ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
          Aegis.MaxProfit.max_profit q = ok r' → r'.val = r.val) := by
    sorry

  /-- For every such c and q, whenever max_profit(prices) returns r and max_profit(q) returns r', we have r' = c * r.
    Preconditions: prices is a nonempty slice with 1 <= len(prices) <= 100000 and 0 <= prices[i] <= 10000 for all i. Let c be a positive integer such that 0 <= c * prices[i] <= 10000 for every i, and let q be the slice of the same length with q[i] = c * prices[i]. -/
  theorem spec_10 (prices q : Slice Std.I64) (c : Int)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
      (hc : 0 < c)
      (hscale_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ c * prices.val[i].val)
      (hscale_hi : ∀ (i : Nat) (hi : i < prices.val.length), c * prices.val[i].val ≤ 10000)
      (hq : vals q = (vals prices).map (fun x => c * x)) :
      ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
        Aegis.MaxProfit.max_profit q = ok r' → r'.val = c * r.val := by
    sorry

  theorem spec_10_neg :
      ¬ (∀ (prices q : Slice Std.I64) (c : Int)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000)
        (hc : 0 < c)
        (hscale_lo : ∀ (i : Nat) (hi : i < prices.val.length), 0 ≤ c * prices.val[i].val)
        (hscale_hi : ∀ (i : Nat) (hi : i < prices.val.length), c * prices.val[i].val ≤ 10000)
        (hq : vals q = (vals prices).map (fun x => c * x)), ∀ r r', Aegis.MaxProfit.max_profit prices = ok r →
          Aegis.MaxProfit.max_profit q = ok r' → r'.val = c * r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, for every k with 1 <= k <= len(prices), r >= max({0} ∪ { prices[j] - prices[i] | 0 <= i < j < k }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_11 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, 1 ≤ k → k ≤ prices.val.length → bestProfit ((vals prices).take k) ≤ r.val := by
    sorry

  theorem spec_11_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ k, 1 ≤ k → k ≤ prices.val.length → bestProfit ((vals prices).take k) ≤ r.val) := by
    sorry

  /-- Whenever max_profit(prices) returns a result r, for every k with 0 <= k < len(prices), r >= max({0} ∪ { prices[j] - prices[i] | k <= i < j < len(prices) }), where max is the largest element of the finite set.
    Preconditions: prices is a nonempty slice of 64-bit signed integers with 1 <= len(prices) <= 100000 and, for every i with 0 <= i < len(prices), 0 <= prices[i] <= 10000. -/
  theorem spec_12 (prices : Slice Std.I64)
      (hlen : 1 ≤ prices.val.length)
      (hlen_ub : prices.val.length ≤ 100000)
      (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
        0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000) :
      ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
        ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val := by
    sorry

  theorem spec_12_neg :
      ¬ (∀ (prices : Slice Std.I64)
        (hlen : 1 ≤ prices.val.length)
        (hlen_ub : prices.val.length ≤ 100000)
        (hbound : ∀ (i : Nat) (hi : i < prices.val.length),
          0 ≤ prices.val[i].val ∧ prices.val[i].val ≤ 10000), ∀ r, Aegis.MaxProfit.max_profit prices = ok r →
          ∀ k, k < prices.val.length → bestProfit ((vals prices).drop k) ≤ r.val) := by
    sorry

  end AegisSpec.MaxProfit
