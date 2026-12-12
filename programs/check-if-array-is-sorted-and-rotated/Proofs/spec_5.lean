import Aegis.Check.Code.Funs
import Mathlib.Data.List.Intervals

/-
Proof of `spec_5` (check-if-array-is-sorted-and-rotated).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

section -- inlined from Aegis.Check.Spec5

/-!
Characterization of `Aegis.Check.check` and the combinatorial argument for spec_5.
-/

open Aeneas Aeneas.Std Result

namespace Aegis.Spec5

open Aegis.Check

namespace Check


/-- Fixpoint equation for `check_loop`. -/
theorem check_loop_eq (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize) :
    check_loop nums n cnt i =
      (do let r ← check_loop.body nums n cnt i
          match r with
            | ControlFlow.cont x => check_loop nums n x.1 x.2
            | ControlFlow.done x => ok x) := by
  conv_lhs => rw [check_loop, Aeneas.Std.loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => rfl
  | done x => rfl

/-- The descent decision at position `p` (compared as `Std.I64`). -/
def dec (nums : Slice Std.I64) (n : ℕ) (p : ℕ) : ℤ :=
  if nums.val[p]! > nums.val[(p + 1) % n]! then 1 else 0

/-- Count of descents from index `i` up to `n`. -/
def loopCount (nums : Slice Std.I64) (n : ℕ) (cnt : ℤ) (i : ℕ) : ℤ :=
  if i < n then loopCount nums n (cnt + dec nums n i) (i + 1) else cnt

/-- Usize addition in bounds reduces to `ok`. -/
theorem uscalar_add_ok (x y : Std.Usize)
    (h : x.val + y.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    (x + y : Std.Result Std.Usize) = ok ⟨x.val + y.val, h⟩ := by
  show UScalar.tryMk Std.UScalarTy.Usize (x.val + y.val) = _
  unfold UScalar.tryMk UScalar.tryMkOpt
  have hb : UScalar.check_bounds Std.UScalarTy.Usize (x.val + y.val) = true := by
    show decide (x.val + y.val < 2 ^ Std.UScalarTy.Usize.numBits) = true
    simpa using h
  simp only [hb, dite_eq_left]
  rfl

/-- Usize modulo by a nonzero divisor reduces to `ok` with the natural mod. -/
theorem uscalar_mod_ok (x y : Std.Usize) (hy : y.val ≠ 0)
    (hlt : x.val % y.val < 2 ^ Std.UScalarTy.Usize.numBits) :
    (x % y : Std.Result Std.Usize) = ok ⟨x.val % y.val, hlt⟩ := by
  show UScalar.rem (ty := Std.UScalarTy.Usize) x y = _
  unfold UScalar.rem
  rw [if_pos (by simpa using hy)]
  congr 1

/-- Indexing a slice in bounds recovers the underlying list element. -/
theorem index_usize_eq (nums : Slice Std.I64) (i : Std.Usize) (h : (↑i : ℕ) < nums.leng) :
    Slice.index_usize nums i = ok (nums.val[(↑i : ℕ)]!) := by
  unfold Slice.index_usize
  have heq : nums[i]? = nums.val[(↑i:ℕ)]? := rfl
  have hlen : (↑i : ℕ) < (nums.val).length := by
    have hle : nums.val.length = nums.leng := Data.ListN.ListN_length nums.list
    rw [hle]; exact h
  rw [heq, List.getElem?_eq_getElem (i := (↑i:ℕ)) hlen]
  rw [List.getElem!_eq_getElem?_getD]
  simp only [List.getElem?_eq_getElem (i := (↑i:ℕ)) hlen, Option.getD_some]

/-- I64 addition when in range reduces to `ok`. -/
theorem iscalar_add_ok (a b : Std.I64)
    (h1 : -(2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) ≤ a.val + b.val)
    (h2 : a.val + b.val < (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1)) :
    (a + b : Std.Result Std.I64) =
      ok (IScalar.ofIntCore (a.val + b.val) ⟨h1, h2⟩) := by
  show IScalar.add (ty := Std.IScalarTy.I64) a b = _
  unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt
  have hb : IScalar.check_bounds Std.IScalarTy.I64 (a.val + b.val) = true := by
    show decide (_ ∧ _) = true
    rw [decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [hb, dite_eq_left, Result.ofOption]

/-- Reduction of the loop body when the index is in range. -/
theorem body_ok (nums : Slice Std.I64) (n : Std.Usize) (cnt : Std.I64) (i : Std.Usize)
    (hlt : (↑i : ℕ) < (↑n : ℕ)) (hleng : (↑n : ℕ) ≤ nums.leng)
    (hbound : (↑i : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits)
    (hmod : ((↑i : ℕ) + 1) % (↑n : ℕ) < 2 ^ Std.UScalarTy.Usize.numBits)
    (hi : (↑i : ℕ) < nums.leng)
    (hnext : ((↑i : ℕ) + 1) % (↑n : ℕ) < nums.leng) :
    check_loop.body nums n cnt i =
      Std.bind (if nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]!
            then cnt + 1#i64 else ok cnt)
            (fun cnt1 => ok (ControlFlow.cont (cnt1, ⟨(↑i:ℕ)+1, hbound⟩))) := by
  have hn0 : (↑n : ℕ) ≠ 0 := by omega
  have hln : i < n := (Bvify.Usize.lt_bv i n).mpr hlt
  -- value of i + 1
  have hadd : (i + 1#usize : Std.Result Std.Usize) = ok ⟨(↑i:ℕ)+1, hbound⟩ := by
    have := uscalar_add_ok i (1#usize) (by simpa using hbound)
    simpa using this
  -- value of (⟨i+1⟩) % n
  have hmodval : ((⟨(↑i:ℕ)+1, hbound⟩ : Std.Usize) % n : Std.Result Std.Usize)
      = ok ⟨((↑i:ℕ)+1) % (↑n:ℕ), hmod⟩ := by
    have := uscalar_mod_ok (⟨(↑i:ℕ)+1, hbound⟩ : Std.Usize) n hn0 hmod
    convert this using 4
    rfl
  unfold check_loop.body
  rw [if_pos hln]
  rw [hadd]
  rw [bind_ok]
  rw [hmodval]
  rw [bind_ok]
  rw [index_usize_eq nums i hi]
  rw [bind_ok]
  have hnextval : ((⟨((↑i:ℕ)+1) % (↑n:ℕ), hmod⟩ : Std.Usize)).val < nums.leng := hnext
  rw [index_usize_eq nums ⟨((↑i:ℕ)+1) % (↑n:ℕ), hmod⟩ hnextval]
  rw [bind_ok]
  rfl

/-- I64 addition of `1#i64` when `cnt` is in safe range. -/
theorem iscalar_add_one_eq (a : Std.I64)
    (h1 : -(2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1) ≤ a.val + 1)
    (h2 : a.val + 1 < (2:ℤ) ^ (Std.IScalarTy.I64.numBits - 1)) :
    (a + 1#i64 : Std.Result Std.I64) = ok (IScalar.ofIntCore (a.val + 1) ⟨h1, h2⟩) :=
  iscalar_add_ok a (1#i64) h1 h2

/-- The descent count value as an `Std.I64`, under a size bound guaranteeing
    the value fits in a 64-bit integer. -/
def descentI64 (nums : Slice Std.I64) (n : ℕ) (i : ℕ) (hn : n < 2 ^ 62) : Std.I64 :=
  IScalar.ofIntCore
    ((((List.range n).filter
        (fun p => i ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % n]!)).length : ℤ))
    (by
      have hb64 : Std.IScalarTy.I64.numBits = 64 := rfl
      rw [hb64]
      have hle : ((List.range n).filter
          (fun p => i ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % n]!)).length ≤ n :=
        (List.length_filter_le _ _).trans (by simp)
      have hc : (((List.range n).filter
            (fun p => i ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % n]!)).length : ℤ) ≤ (n:ℤ) := by
        exact_mod_cast hle
      have hn2 : (n:ℤ) < (2:ℤ) ^ 62 := by exact_mod_cast Nat.lt_of_lt_of_le hn (by norm_num)
      have hpos : (0:ℤ) < (2:ℤ) ^ (64 - 1) := by positivity
      have hle63 : (2:ℤ) ^ 62 ≤ (2:ℤ) ^ (64 - 1) := by norm_num
      have hnn : (0:ℤ) ≤ (((List.range n).filter
            (fun p => i ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % n]!)).length : ℤ) := by positivity
      constructor
      · linarith
      · linarith)

/-- Splitting the descent filter at the current index `i`. -/
theorem filter_range_split (n i : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((List.range n).filter (fun p => i ≤ p ∧ Q p)).length
      = (if i < n ∧ Q i then 1 else 0)
        + ((List.range n).filter (fun p => i + 1 ≤ p ∧ Q p)).length := by
  rcases lt_or_ge i n with hin | hge
  · have e1 : List.range n = List.range i ++ (i :: List.Ico (i+1) n) := by
      have ha : List.range n = List.range i ++ List.Ico i n := by
        rw [← List.Ico.zero_bot n, ← List.Ico.zero_bot i,
          List.Ico.append_consecutive (Nat.zero_le i) (le_of_lt hin)]
      have hb : List.Ico i n = i :: List.Ico (i+1) n := List.Ico.eq_cons hin
      rw [ha, hb]
    rw [e1]
    simp only [List.filter_append, List.filter_cons]
    have hhead : decide (i ≤ i ∧ Q i) = decide (Q i) := by simp
    rw [hhead]
    have hP1 : ((List.range i).filter (fun p => i ≤ p ∧ Q p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rw [List.mem_range] at hp
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]
      rintro ⟨h, _⟩
      omega
    have hP2 : ((List.range i).filter (fun p => i + 1 ≤ p ∧ Q p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rw [List.mem_range] at hp
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]
      rintro ⟨h, _⟩
      omega
    have hQ1 : ((List.Ico (i+1) n).filter (fun p => i ≤ p ∧ Q p))
        = (List.Ico (i+1) n).filter Q := by
      apply List.filter_congr
      intro p hp
      rw [List.Ico.mem] at hp
      rw [decide_eq_decide]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    have hQ2 : ((List.Ico (i+1) n).filter (fun p => i + 1 ≤ p ∧ Q p))
        = (List.Ico (i+1) n).filter Q := by
      apply List.filter_congr
      intro p hp
      rw [List.Ico.mem] at hp
      rw [decide_eq_decide]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hP1, hP2, hQ1, hQ2]
    have hfalse : decide (i + 1 ≤ i ∧ Q i) = false := by simp
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, List.nil_append]
    congr 1
    by_cases hQi : Q i
    · rw [if_pos hQi, if_pos ⟨hin, hQi⟩]; simp [Nat.add_comm]
    · rw [if_neg (by simpa using hQi), if_neg (by rintro ⟨_, h⟩; exact hQi h)]; simp
  · have hL : ((List.range n).filter (fun p => i ≤ p ∧ Q p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rw [List.mem_range] at hp
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]
      rintro ⟨h, _⟩
      omega
    have hR : ((List.range n).filter (fun p => i + 1 ≤ p ∧ Q p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rw [List.mem_range] at hp
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]
      rintro ⟨h, _⟩
      omega
    rw [hL, hR]
    simp only [List.length_nil]
    rw [if_neg (by rintro ⟨h, _⟩; omega)]

/-- Characterization of `check_loop`: starting from `i`, the loop counts the
    descents among positions `i, i+1, ..., n-1`. -/
theorem check_loop_cnt (nums : Slice Std.I64) (n : Std.Usize)
    (hn : (↑n : ℕ) = nums.leng) (hn100 : (↑n : ℕ) ≤ 100) (hn63 : (↑n : ℕ) < 2 ^ 62)
    (cnt : Std.I64) (i : Std.Usize) (hi : (↑i : ℕ) ≤ (↑n : ℕ))
    (hinv : cnt.val + ((List.range (↑n:ℕ)).filter
        (fun p => (↑i:ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ (↑n : ℕ)) :
    ∃ v : Std.I64, check_loop nums n cnt i = ok v ∧
      v.val = cnt.val + (((List.range (↑n:ℕ)).filter
        (fun p => (↑i:ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length) := by
  -- strong induction on the remaining number of iterations
  obtain ⟨m, hm⟩ : ∃ m, (↑n : ℕ) - (↑i : ℕ) = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing cnt i with
  | _ m IH =>
    have hnumbits : 32 ≤ Std.UScalarTy.Usize.numBits := System.Platform.le_numBits
    rcases Nat.lt_or_ge (↑i : ℕ) (↑n : ℕ) with hlt | hge
    · -- in range: unfold one iteration
      have hleng : (↑n : ℕ) ≤ nums.leng := hn.le
      have hbound : (↑i : ℕ) + 1 < 2 ^ Std.UScalarTy.Usize.numBits := by
        calc (↑i : ℕ) + 1 ≤ (↑n : ℕ) := hlt
          _ ≤ 100 := hn100
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
      have hn0 : 0 < (↑n : ℕ) := by omega
      have hmod : ((↑i : ℕ) + 1) % (↑n : ℕ) < 2 ^ Std.UScalarTy.Usize.numBits := by
        have hmn : ((↑i : ℕ) + 1) % (↑n : ℕ) < (↑n : ℕ) := Nat.mod_lt _ hn0
        calc ((↑i : ℕ) + 1) % (↑n : ℕ) < (↑n : ℕ) := hmn
          _ ≤ 100 := hn100
          _ < 2 ^ 32 := by norm_num
          _ ≤ 2 ^ Std.UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hnumbits
      have hi_lt : (↑i : ℕ) < nums.leng := by omega
      have hmodlt : ((↑i : ℕ) + 1) % (↑n : ℕ) < (↑n : ℕ) := Nat.mod_lt _ hn0
      have hnext : ((↑i : ℕ) + 1) % (↑n : ℕ) < nums.leng := by omega
      have hbody := body_ok nums n cnt i hlt hleng hbound hmod hi_lt hnext
      -- the next index
      set i' : Std.Usize := ⟨(↑i : ℕ) + 1, hbound⟩ with hi'
      have hi'val : (↑i' : ℕ) = (↑i : ℕ) + 1 := rfl
      have hi'le : (↑i' : ℕ) ≤ (↑n : ℕ) := by omega
      have hmn' : (↑n : ℕ) - (↑i' : ℕ) < m := by omega
      -- bounds for cnt value
      have hb64 : Std.IScalarTy.I64.numBits = 64 := rfl
      have hcnt_lo : -(2:ℤ) ^ (64 - 1) ≤ cnt.val := by have := cnt.hmin; rwa [hb64] at this
      have hcnt_hi : cnt.val < (2:ℤ) ^ (64 - 1) := by have := cnt.hmax; rwa [hb64] at this
      have hcnt1lo : -(2:ℤ) ^ (64 - 1) ≤ cnt.val + 1 := by linarith
      have hcnt_ub : cnt.val ≤ (↑n : ℕ) := by
        have := hinv
        omega
      have hcnt1hi : cnt.val + 1 < (2:ℤ) ^ (64 - 1) := by
        have h1 : (cnt.val : ℤ) ≤ 100 := by
          have : (cnt.val : ℤ) ≤ (↑n : ℤ) := by exact_mod_cast hcnt_ub
          have hn100z : (↑n : ℤ) ≤ 100 := by exact_mod_cast hn100
          linarith
        have hbig : (101 : ℤ) < (2:ℤ) ^ (64 - 1) := by norm_num
        linarith
      -- the next count value, as an I64, in both cases
      set cnt1 : Std.I64 :=
        (if nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]! then
            IScalar.ofIntCore (cnt.val + 1) ⟨hcnt1lo, hcnt1hi⟩ else cnt) with hcnt1def
      -- the descent filter split at index i
      have hsplit := filter_range_split (↑n:ℕ) (↑i:ℕ)
        (fun p => nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)
      -- relate the two filters (from i' = from i+1)
      have hfilter_eq : ((List.range (↑n:ℕ)).filter
          (fun p => (↑i':ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length
          = ((List.range (↑n:ℕ)).filter
              (fun p => (↑i:ℕ) + 1 ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length := by
        congr 1
      -- case split on the descent condition
      by_cases hc : nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]!
      · -- descent: body returns cnt + 1
        have hcnt1val : cnt1.val = cnt.val + 1 := by
          rw [hcnt1def, if_pos hc]; exact IScalar.ofInt_val_eq _
        have hinv1 : cnt1.val + ((List.range (↑n:ℕ)).filter
            (fun p => (↑i':ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ (↑n : ℕ) := by
          rw [hfilter_eq, hcnt1val]
          have hc' : (if (↑i:ℕ) < (↑n:ℕ) ∧
              nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]! then (1:ℕ) else 0) = 1 := by
            rw [if_pos ⟨hlt, hc⟩]
          rw [hsplit] at hinv
          rw [hc'] at hinv
          omega
        have hIH := IH ((↑n : ℕ) - (↑i' : ℕ)) hmn' cnt1 i' hi'le hinv1 rfl
        have hbody' : check_loop.body nums n cnt i
            = Std.bind (ok (cnt1)) (fun cnt1 => ok (ControlFlow.cont (cnt1, i'))) := by
          rw [hbody]
          congr 1
          rw [if_pos hc, hcnt1def, if_pos hc]
          exact iscalar_add_one_eq cnt (by rw [hb64]; linarith) (by rw [hb64]; linarith)
        obtain ⟨v, hv1, hv2⟩ := hIH
        have hstep : check_loop nums n cnt i = check_loop nums n cnt1 i' := by
          rw [check_loop_eq, hbody']
          simp only [bind_ok]
        refine ⟨v, ?_, ?_⟩
        · show check_loop nums n cnt i = ok v
          exact hstep.trans hv1
        · -- v.val = cnt.val + filter(from i)
          rw [hv2, hfilter_eq, hsplit]
          have hcond : (↑i:ℕ) < (↑n:ℕ) ∧
              nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]! := ⟨hlt, hc⟩
          rw [if_pos hcond]
          omega
      · -- no descent: body returns ok cnt
        have hcnt1val : cnt1.val = cnt.val := by rw [hcnt1def, if_neg hc]
        have hinv1 : cnt1.val + ((List.range (↑n:ℕ)).filter
            (fun p => (↑i':ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ (↑n : ℕ) := by
          rw [hfilter_eq, hcnt1val]
          have hcond : ¬ ((↑i:ℕ) < (↑n:ℕ) ∧
              nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]!) := by
            rintro ⟨_, h⟩; exact hc h
          rw [hsplit, if_neg hcond] at hinv
          omega
        have hcnt_eq : cnt1 = cnt := by rw [hcnt1def, if_neg hc]
        have hIH := IH ((↑n : ℕ) - (↑i' : ℕ)) hmn' cnt1 i' hi'le hinv1 rfl
        have hbody' : check_loop.body nums n cnt i
            = ok (ControlFlow.cont (cnt, i')) := by
          rw [hbody, if_neg hc]
          simp only [bind_ok]
        obtain ⟨v, hv1, hv2⟩ := hIH
        rw [hcnt_eq] at hv1 hv2
        refine ⟨v, ?_, ?_⟩
        · rw [check_loop_eq, hbody']
          simp only [bind_ok]
          exact hv1
        · rw [hv2, hfilter_eq, hsplit]
          have hcond : ¬ ((↑i:ℕ) < (↑n:ℕ) ∧
              nums.val[(↑i:ℕ)]! > nums.val[((↑i:ℕ)+1) % (↑n:ℕ)]!) := by
            rintro ⟨_, h⟩; exact hc h
          rw [if_neg hcond]
          omega
    · -- i ≥ n, so i = n (since hi : i ≤ n): base case
      have heq : (↑i : ℕ) = (↑n : ℕ) := le_antisymm hi hge
      -- base: loop terminates immediately
      have hbody : check_loop.body nums n cnt i = ok (ControlFlow.done cnt) := by
        unfold check_loop.body
        have hln : ¬ (i < n) := by
          intro hlt
          have hle : (↑i : ℕ) < (↑n : ℕ) := (Bvify.Usize.lt_bv i n).mp hlt
          exact absurd heq (by omega)
        rw [if_neg hln]
      rw [check_loop_eq, hbody, bind_ok]
      refine ⟨cnt, rfl, ?_⟩
      -- the filter from i = n is empty
      have hempty : ((List.range (↑n:ℕ)).filter
          (fun p => (↑i:ℕ) ≤ p ∧ nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rw [List.mem_range] at hp
        simp only [Bool.not_eq_true, decide_eq_false_iff_not]
        rintro ⟨h, _⟩
        omega
      rw [hempty]
      simp

/-- Relation between `Slice.len` and the underlying list length. -/
theorem slice_len_eq (nums : Slice Std.I64) :
    ((Slice.len nums : ℕ) : ℕ) = nums.leng := by
  unfold Slice.len
  show ((UScalar.ofNatCore (nums.val.length) _ : Std.Usize) : ℕ) = nums.leng
  rw [← Data.ListN.ListN_length nums.list]
  rfl

/-- Reduction of `check` given the value returned by the loop and nonempty input. -/
theorem check_reduce (nums : Slice Std.I64) (v : Std.I64)
    (hn : Slice.len nums ≠ 0#usize)
    (hv : check_loop nums (Slice.len nums) 0#i64 0#usize = ok v) :
    Aegis.Check.check nums = ok (decide (v ≤ 1#i64)) := by
  conv_lhs => rw [Aegis.Check.check]
  simp only [hn, ite_false, if_false]
  rw [hv, bind_ok]

end Check

/-- Combinatorial core: if there is at most one descent position in a cyclic
    array of length `N ≥ 1`, then some rotation `s < N` is non-decreasing on
    all adjacent pairs. -/
theorem cyc_of_atMostOneDescent (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℤ)
    (hdesc : ((List.range N).filter
        (fun p => a p > a ((p + 1) % N))).length ≤ 1) :
    ∃ s, s < N ∧ ∀ j, j < N - 1 →
      a ((s + j) % N) ≤ a ((s + j + 1) % N) := by
  classical
  set D := (List.range N).filter (fun p => a p > a ((p + 1) % N)) with hD
  rcases Nat.lt_or_ge D.length 1 with h0 | h1
  · -- no descents: every adjacent pair is ≤, take s = 0
    have hlen0 : D.length = 0 := by omega
    have hempty : D = [] := List.length_eq_zero_iff.mp hlen0
    -- no descent at any position in [0,N)
    have hnodesc : ∀ p, p < N → ¬ (a p > a ((p + 1) % N)) := by
      intro p hp hdes
      have : p ∈ D := by
        rw [hD, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hp, hdes⟩
      rw [hempty] at this; exact absurd this (by simp)
    refine ⟨0, by omega, ?_⟩
    intro j hj
    have := hnodesc ((0 + j) % N) (Nat.mod_lt _ (by omega))
    simpa using le_of_not_gt this
  · -- exactly one descent at some position d
    have hlen1 : D.length = 1 := le_antisymm hdesc h1
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen1
    have hdmem : d ∈ D := by rw [hd]; simp
    have hdrange : d < N := by
      have := hdmem; rw [hD, List.mem_filter, List.mem_range] at this; exact this.1
    have hdesat : a d > a ((d + 1) % N) := by
      have := hdmem; rw [hD, List.mem_filter, decide_eq_true_eq] at this; exact this.2
    -- no descent anywhere else in [0,N) except d
    have hother : ∀ p, p < N → p ≠ d → ¬ (a p > a ((p + 1) % N)) := by
      intro p hp hpne hdes
      have hmem : p ∈ D := by
        rw [hD, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hp, hdes⟩
      rw [hd] at hmem
      simp only [List.mem_singleton] at hmem
      exact hpne hmem
    -- choose s = (d + 1) % N
    refine ⟨(d + 1) % N, Nat.mod_lt _ (by omega), ?_⟩
    intro j hj
    -- positions s+j and s+j+1, with s = (d+1)%N
    set s := (d + 1) % N with hs
    -- We must show a ((s+j)%N) ≤ a ((s+j+1)%N).
    -- Suppose not: then there is a descent at p = (s+j)%N.
    by_contra hcon
    push_neg at hcon
    have hp_lt : (s + j) % N < N := Nat.mod_lt _ (by omega)
    have hdescent : a ((s + j) % N) > a (((s + j) % N + 1) % N) := by
      have heq1 : ((s + j) % N + 1) % N = (s + j + 1) % N :=
        Nat.mod_add_mod (s + j) N 1
      rw [heq1]; exact hcon
    -- so (s+j)%N is a descent position, hence in [0,N) and equals d
    have hmem : (s + j) % N ∈ D := by
      rw [hD, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hp_lt, hdescent⟩
    rw [hd] at hmem
    simp only [List.mem_singleton] at hmem
    set p := (s + j) % N with hp
    -- p = d, so the descent is at d. But we must check this is consistent.
    -- The pair (p, p+1) = (d, d+1). But p = (s+j)%N and s = (d+1)%N.
    -- We derive a contradiction: a descent at p=d is fine, but we need p ≠ d
    -- unless this is the excluded position. Show p ≠ d leads to contra;
    -- here p = d exactly. We need another argument.
    -- The pair after p: position (p+1)%N. We have p = d, so (p+1)%N = (d+1)%N = s.
    -- Now consider: is there actually a descent at d? Yes (hdesat). That's allowed.
    -- So why contradiction? Because j < N-1 means the pair (p,p+1) with p=d appears
    -- only when the rotation wraps. We need: p = d forces j to be the last index.
    -- Actually the descent at p=d IS the excluded one. We must show p ≠ d for j<N-1.
    -- Position mapping: position (s+k)%N corresponds to rotation index k.
    -- p = (s+j)%N means rotation index j. The descent at p=d means d = (s+j)%N.
    -- Then j ≡ d - s (mod N). s = (d+1)%N. d - s ≡ d - (d+1) = -1 ≡ N-1 (mod N).
    -- So j ≡ N-1 (mod N). With 0 ≤ j < N-1, impossible.
    have hjval : j < N - 1 := hj
    -- s + j ≡ d (mod N), and s ≡ d + 1 (mod N), so j + 1 ≡ 0 (mod N)
    have hcong : (s + j) % N = d := hmem ▸ rfl
    -- s ≡ d + 1 (mod N)
    have ms : Nat.ModEq N s (d + 1) := by
      rw [hs]; exact (Nat.mod_modEq (d + 1) N)
    -- s + j ≡ d (mod N)
    have msj : Nat.ModEq N (s + j) d := by
      have : Nat.ModEq N ((s + j) % N) (s + j) := Nat.mod_modEq (s + j) N
      rw [hcong] at this
      exact this.symm
    -- combine: (d+1) + j ≡ d (mod N)
    have mcomb : Nat.ModEq N ((d + 1) + j) d := by
      have : Nat.ModEq N (s + j) ((d + 1) + j) := ms.add_right j
      exact (msj.symm.trans this).symm
    -- d ≤ d + 1 + j, so N ∣ ((d+1)+j) - d = j + 1
    have hSdvd : N ∣ (j + 1) := by
      have hle : d ≤ (d + 1) + j := by omega
      have hdvd := (Nat.modEq_iff_dvd' hle).mp mcomb.symm
      have heqsub : (d + 1) + j - d = j + 1 := by omega
      rwa [heqsub] at hdvd
    -- N ∣ (j+1) but 1 ≤ j+1 ≤ N-1 < N
    have hj1 : 1 ≤ j + 1 := by omega
    have hj2 : j + 1 < N := by omega
    have := Nat.le_of_dvd (by omega) hSdvd
    omega

end Aegis.Spec5

end -- Aegis.Check.Spec5

/-!
# Specifications of `Aegis.Check.check`

LeetCode problem `check-if-array-is-sorted-and-rotated`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.Check

open Aegis.Check

def elt (nums : Slice Std.I64) (i : ℕ) : ℤ :=
  match nums.val[i]? with
  | some x => x.val
  | none => 0

def eltMod (nums : Slice Std.I64) (i : ℤ) : ℤ :=
  elt nums ((i % (nums.val.length : ℤ)).toNat)

abbrev DescendingAt (nums : Slice Std.I64) (i : ℕ) : Prop :=
  elt nums i > elt nums ((i + 1) % nums.val.length)

def descentCount (nums : Slice Std.I64) : ℕ :=
  ((List.range nums.val.length).filter (fun i => DescendingAt nums i)).length

def CycSortedFrom (nums : Slice Std.I64) (s : ℕ) : Prop :=
  ∀ j, j < nums.val.length - 1 →
    elt nums ((s + j) % nums.val.length) ≤ elt nums ((s + j + 1) % nums.val.length)

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail) and r = true if and only if there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n]. (This says nums is a rotation of a non-decreasing array.)
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_1 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧
      (r = true ↔ ∃ s, s < nums.val.length ∧ CycSortedFrom nums s)) := by
  sorry

/-- Let n = len(nums). The function returns a result r (i.e., it does not fail).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_2 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r) := by
  sorry

/-- Let n = len(nums). The function returns true if and only if the number of indices i with 0 <= i < n such that nums[i] > nums[(i+1) mod n] is at most 1.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_3 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1) := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∃ r, Aegis.Check.check nums = ok r ∧ (r = true ↔ descentCount nums ≤ 1)) := by
  sorry

/-- Let n = len(nums). For every integer k, let nums' be the slice of length n defined by nums'[i] = nums[(i+k) mod n] for 0 <= i < n. Then the function returns the same boolean result on nums' as it does on nums (i.e., check(nums') = check(nums)).
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_4 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ (k : ℤ) (nums' : Slice Std.I64),
      nums'.val.length = nums.val.length →
      (∀ i, i < nums.val.length → elt nums' i = eltMod nums ((i : ℤ) + k)) →
      Aegis.Check.check nums' = Aegis.Check.check nums) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_5 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s := by
  classical
  intro r hr hrt
  set N := nums.val.length with hNdef
  have hN1 : 1 ≤ N := hlen_lb
  -- bridge: elt nums q = nums.val[q]! for in-range q
  have elt_eq : ∀ q, q < N → elt nums q = nums.val[q]! := by
    intro q hq
    have hlen : q < nums.val.length := hq
    unfold elt
    rw [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (i := q) hlen]
    rfl
  -- the size-bound facts
  have hn63 : N < 2 ^ 62 := by
    calc N ≤ 100 := hlen_ub
      _ < 2 ^ 62 := by norm_num
  -- unfold check
  set n : Std.Usize := Slice.len nums with hn_def
  have hnN : (↑n : ℕ) = N := by
    rw [hn_def, Aegis.Spec5.Check.slice_len_eq, hNdef]
    exact (Data.ListN.ListN_length nums.list).symm
  have hnN100 : (↑n : ℕ) ≤ 100 := by rw [hnN]; exact hlen_ub
  have hn_len : (↑n : ℕ) = nums.leng := by
    rw [hn_def]; exact Aegis.Spec5.Check.slice_len_eq nums
  -- n ≠ 0
  have hn0 : n ≠ 0#usize := by
    intro h
    have : (↑n : ℕ) = 0 := by rw [h]; rfl
    omega
  -- run check_loop to get the count value
  have hn63n : (↑n : ℕ) < 2 ^ 62 := by rw [hnN]; exact hn63
  have hinv : (0#i64).val + ((List.range (↑n:ℕ)).filter
      (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
        nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ (↑n : ℕ) := by
    have h0i : (0#i64).val = 0 := rfl
    rw [h0i]
    have hle : ((List.range (↑n:ℕ)).filter
        (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
          nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ (↑n:ℕ) := by
      calc ((List.range (↑n:ℕ)).filter
            (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
              nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length
            ≤ (List.range (↑n:ℕ)).length := List.length_filter_le _ _
        _ = (↑n:ℕ) := by rw [List.length_range]
    omega
  obtain ⟨v, hloop, hvval⟩ := Aegis.Spec5.Check.check_loop_cnt nums n hn_len hnN100 hn63n
    (0#i64) (0#usize) (by simp) hinv
  -- the result of check
  have hres : Aegis.Check.check nums = ok (decide (v ≤ 1#i64)) :=
    Aegis.Spec5.Check.check_reduce nums v hn0 hloop
  -- combine with hr and hrt
  rw [hres] at hr
  have hbool : (decide (v ≤ 1#i64)) = true := by
    have h : decide (v ≤ 1#i64) = r := by
      simp only [Result.ok.injEq] at hr
      exact hr
    rw [h, hrt]
  have hvle : v.val ≤ 1 := by
    have hle : v ≤ 1#i64 := decide_eq_true_eq.mp hbool
    exact Int.le_def.mpr hle
  -- the filter length ≤ 1
  have hfilter_le : ((List.range (↑n:ℕ)).filter
      (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
        nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length ≤ 1 := by
    have hvval2 : v.val = ((List.range (↑n:ℕ)).filter
        (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
          nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!)).length := by
      rw [hvval]
      have h0i : (0#i64).val = 0 := rfl
      rw [h0i]; ring
    omega
  -- translate to a filter over N with the plain predicate
  have hfilterN : ((List.range N).filter
      (fun p => nums.val[p]! > nums.val[(p + 1) % N]!)).length ≤ 1 := by
    have heqfilter : ((List.range (↑n:ℕ)).filter
        (fun p => ((0#usize : Std.Usize) : ℕ) ≤ p ∧
          nums.val[p]! > nums.val[(p + 1) % (↑n:ℕ)]!))
        = ((List.range N).filter
            (fun p => nums.val[p]! > nums.val[(p + 1) % N]!)) := by
      rw [hnN]
      apply List.filter_congr
      intro p hp
      have h0u : ((0#usize : Std.Usize) : ℕ) = 0 := rfl
      rw [h0u]
      simp
    rw [heqfilter] at hfilter_le
    exact hfilter_le
  -- apply the combinatorial core
  obtain ⟨s, hs_lt, hs_sorted⟩ := Aegis.Spec5.cyc_of_atMostOneDescent N hN1
    (fun p => nums.val[p]!) hfilterN
  refine ⟨s, hs_lt, ?_⟩
  intro j hj
  have h1 := hs_sorted j hj
  -- translate via elt_eq
  rw [elt_eq _ (Nat.mod_lt _ (by omega)), elt_eq _ (Nat.mod_lt _ (by omega))]
  exact h1

theorem spec_5_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧ CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true, there exists an integer s with 0 <= s < n such that: (1) nums[s] <= nums[i] for every i with 0 <= i < n (i.e., nums[s] is a minimum element), and (2) for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_6 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      ∃ s, s < nums.val.length ∧
        (∀ i, i < nums.val.length → elt nums s ≤ elt nums i) ∧
        CycSortedFrom nums s) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, there exist two distinct indices i and j with 0 <= i < n, 0 <= j < n, i != j, such that nums[i] > nums[(i+1) mod n] and nums[j] > nums[(j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_7 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ i ≠ j ∧
        DescendingAt nums i ∧ DescendingAt nums j) := by
  sorry

/-- Let n = len(nums). Whenever the function returns false, for every integer s with 0 <= s < n there exists an index j with 0 <= j < n-1 such that nums[(s+j) mod n] > nums[(s+j+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_8 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length) := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = false →
      ∀ s, s < nums.val.length →
        ∃ j, j < nums.val.length - 1 ∧
          elt nums ((s + j) % nums.val.length) > elt nums ((s + j + 1) % nums.val.length)) := by
  sorry

/-- Let n = len(nums). Whenever the function returns true and not all elements of nums are equal (i.e., there exist i and j with 0 <= i < n, 0 <= j < n such that nums[i] != nums[j]), there is exactly one index i with 0 <= i < n such that nums[i] > nums[(i+1) mod n].
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_9 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), ∀ r, Aegis.Check.check nums = ok r → r = true →
      (∃ i, ∃ j, i < nums.val.length ∧ j < nums.val.length ∧ elt nums i ≠ elt nums j) →
      ∃! i, i < nums.val.length ∧ DescendingAt nums i) := by
  sorry

/-- Let n = len(nums). If there exists an integer s with 0 <= s < n such that for every j with 0 <= j < n-1, nums[(s+j) mod n] <= nums[(s+j+1) mod n], then the function returns true.
  Preconditions: 1 <= len(nums) <= 100 and for every i with 0 <= i < len(nums), 1 <= nums[i] <= 100. -/
theorem spec_10 (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100) :
    (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (nums : Slice Std.I64)
    (hlen_lb : 1 ≤ nums.val.length) (hlen_ub : nums.val.length ≤ 100)
    (hrange : ∀ i, i < nums.val.length → 1 ≤ elt nums i ∧ elt nums i ≤ 100), (∃ s, s < nums.val.length ∧ CycSortedFrom nums s) →
      Aegis.Check.check nums = ok true) := by
  sorry

end AegisSpec.Check
