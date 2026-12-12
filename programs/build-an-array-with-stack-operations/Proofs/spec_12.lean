import Aegis.BuildArray.Code.Funs

/-
Proof of `spec_12` (build-an-array-with-stack-operations).
Contributor: Anish
Organization: Axiom Math
System: Axiom Prover
-/

/-!
# Specifications of `Aegis.BuildArray.build_array`

LeetCode problem `build-an-array-with-stack-operations`. Each `spec_<n>` theorem states one property of the function.
-/

open Aeneas Aeneas.Std Result

namespace AegisSpec.BuildArray

def pushBytes : List Std.U8 := [80#u8, 117#u8, 115#u8, 104#u8]

def popBytes : List Std.U8 := [80#u8, 111#u8, 112#u8]

def opsOf (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : List (List Std.U8) :=
  r.val.map (fun v => v.val)

def targetVals (target : Slice Std.I64) : List Int :=
  target.val.map (fun x => x.val)

def StrictlyIncreasing (l : List Int) : Prop :=
  ∀ (i j : Nat) (hij : i < j) (hj : j < l.length), l[i]'(by omega) < l[j]'hj

structure Machine where

  stack : List Int

  pushes : Int

  popped : List Int

def Machine.init : Machine := { stack := [], pushes := 0, popped := [] }

def step? (stream : Int) (m : Machine) (op : List Std.U8) : Option Machine :=
  if op = pushBytes then
    (if m.pushes + 1 ≤ stream then
      some { stack := m.stack ++ [m.pushes + 1], pushes := m.pushes + 1, popped := m.popped }
     else none)
  else if op = popBytes then
    match m.stack.getLast? with
    | none => none
    | some v => some { stack := m.stack.dropLast, pushes := m.pushes, popped := m.popped ++ [v] }
  else none

def exec (stream : Int) (ops : List (List Std.U8)) (m : Machine) : Option Machine :=
  ops.foldl (fun acc op => acc.bind (fun m => step? stream m op)) (some m)

def run (stream : Int) (ops : List (List Std.U8)) : Option Machine :=
  exec stream ops Machine.init

def Legal (stream : Int) (ops : List (List Std.U8)) : Prop :=
  ∃ m, run stream ops = some m

def finalStack (stream : Int) (ops : List (List Std.U8)) : Option (List Int) :=
  (run stream ops).map (fun m => m.stack)

def stackAfter (stream : Int) (ops : List (List Std.U8)) (k : Nat) : Option (List Int) :=
  finalStack stream (ops.take k)

def popCount (stream : Int) (ops : List (List Std.U8)) (v : Int) : Option Nat :=
  (run stream ops).map (fun m => (m.popped.filter (fun x => x = v)).length)

/-- The function returns a result r (it does not fail), and r is a valid answer in the following complete sense. Let PushBytes be [80,117,115,104] and PopBytes be [80,111,112]. Every entry of r is exactly PushBytes or exactly PopBytes. Execute r from an empty stack: scan entries left to right; a Push entry appends the next unused integer from the stream 1,2,...,n (the first Push appends 1, the second appends 2, and so on), and a Pop entry removes the current top element. This execution is legal: no Push attempts to append an integer greater than n, and no Pop is applied to an empty stack. After executing all entries of r, the stack from bottom to top is exactly target (same length and same elements in the same order). Finally, for every k with 0 <= k < len(r), after executing only the first k entries of r the stack is not equal to target; so target is first reached exactly at the end of r.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_1 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target)) :
    ∃ r : alloc.vec.Vec (alloc.vec.Vec Std.U8),
      Aegis.BuildArray.build_array target n = ok r ∧
      (∀ op ∈ opsOf r, op = pushBytes ∨ op = popBytes) ∧
      finalStack n.val (opsOf r) = some (targetVals target) ∧
      (∀ k, k < (opsOf r).length → stackAfter n.val (opsOf r) k ≠ some (targetVals target)) := by
  sorry

theorem spec_1_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target)), ∃ r : alloc.vec.Vec (alloc.vec.Vec Std.U8),
      Aegis.BuildArray.build_array target n = ok r ∧
      (∀ op ∈ opsOf r, op = pushBytes ∨ op = popBytes) ∧
      finalStack n.val (opsOf r) = some (targetVals target) ∧
      (∀ k, k < (opsOf r).length → stackAfter n.val (opsOf r) k ≠ some (targetVals target))) := by
  sorry

/-- The function returns a result r; that is, there exists an r with build_array target n = Result.ok r. In particular, on every input satisfying the preconditions the function does not fail, overflow, or panic.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_2 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target)) :
    ∃ r : alloc.vec.Vec (alloc.vec.Vec Std.U8), Aegis.BuildArray.build_array target n = ok r := by
  sorry

theorem spec_2_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target)), ∃ r : alloc.vec.Vec (alloc.vec.Vec Std.U8), Aegis.BuildArray.build_array target n = ok r) := by
  sorry

/-- Whenever build_array target n returns a result r, for every j with 0 <= j < len(r), the entry r[j] is either the byte vector [80,117,115,104] (ASCII Push) or the byte vector [80,111,112] (ASCII Pop). No other bytes or lengths occur.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_3 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ∀ (j : Nat) (hj : j < (opsOf r).length),
      (opsOf r)[j]'hj = pushBytes ∨ (opsOf r)[j]'hj = popBytes := by
  sorry

theorem spec_3_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ∀ (j : Nat) (hj : j < (opsOf r).length),
      (opsOf r)[j]'hj = pushBytes ∨ (opsOf r)[j]'hj = popBytes) := by
  sorry

/-- Whenever build_array target n returns a result r, interpret entries as Push = [80,117,115,104] and Pop = [80,111,112] and execute r as described in the problem (the k-th Push appends k; Pop removes the top). Then this execution is legal: for every prefix of r, the number of Pop entries in that prefix is at most the number of Push entries in that prefix, and the total number of Push entries in r is at most n. Equivalently, no Pop is applied to an empty stack and no Push reads an integer larger than n.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_4 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    Legal n.val (opsOf r) ∧
      (∀ k, k ≤ (opsOf r).length →
        (((opsOf r).take k).filter (fun op => op = popBytes)).length ≤
          (((opsOf r).take k).filter (fun op => op = pushBytes)).length) ∧
      (((opsOf r).filter (fun op => op = pushBytes)).length : Int) ≤ n.val := by
  sorry

theorem spec_4_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), Legal n.val (opsOf r) ∧
      (∀ k, k ≤ (opsOf r).length →
        (((opsOf r).take k).filter (fun op => op = popBytes)).length ≤
          (((opsOf r).take k).filter (fun op => op = pushBytes)).length) ∧
      (((opsOf r).filter (fun op => op = pushBytes)).length : Int) ≤ n.val) := by
  sorry

/-- Whenever build_array target n returns a result r, with entries interpreted as Push = [80,117,115,104] and Pop = [80,111,112] and executed legally from the empty stack (the k-th Push appends k; Pop removes the top), the final stack is exactly target: its length is len(target), and for every i with 0 <= i < len(target), the i-th element from the bottom equals target[i].
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_5 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    finalStack n.val (opsOf r) = some (targetVals target) := by
  sorry

theorem spec_5_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), finalStack n.val (opsOf r) = some (targetVals target)) := by
  sorry

/-- Whenever build_array target n returns a result r, no proper prefix of r builds target. That is, for every k with 0 <= k < len(r), if the first k entries of r are executed legally under the standard Push/Pop interpretation, the resulting stack is not equal to target. Hence target is reached for the first time only after the whole sequence r has been executed.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_6 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ∀ k, k < (opsOf r).length → stackAfter n.val (opsOf r) k ≠ some (targetVals target) := by
  sorry

theorem spec_6_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ∀ k, k < (opsOf r).length → stackAfter n.val (opsOf r) k ≠ some (targetVals target)) := by
  sorry

/-- Whenever build_array target n returns a result r, r is nonempty and its last entry r[len(r)-1] is the Push byte vector [80,117,115,104].
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_7 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    opsOf r ≠ [] ∧ (opsOf r).getLast? = some pushBytes := by
  sorry

theorem spec_7_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), opsOf r ≠ [] ∧ (opsOf r).getLast? = some pushBytes) := by
  sorry

/-- Whenever build_array target n returns a result r, the number of entries of r equal to the Push byte vector [80,117,115,104] is exactly target[len(target)-1], which is the largest element of target.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_8 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    (((opsOf r).filter (fun op => op = pushBytes)).length : Int)
      = (target.val[target.val.length - 1]'(by omega)).val := by
  sorry

theorem spec_8_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), (((opsOf r).filter (fun op => op = pushBytes)).length : Int)
      = (target.val[target.val.length - 1]'(by omega)).val) := by
  sorry

/-- Whenever build_array target n returns a result r, the number of entries of r equal to the Pop byte vector [80,111,112] is exactly target[len(target)-1] - len(target) (as a mathematical integer).
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_9 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    (((opsOf r).filter (fun op => op = popBytes)).length : Int)
      = (target.val[target.val.length - 1]'(by omega)).val - (target.val.length : Int) := by
  sorry

theorem spec_9_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), (((opsOf r).filter (fun op => op = popBytes)).length : Int)
      = (target.val[target.val.length - 1]'(by omega)).val - (target.val.length : Int)) := by
  sorry

/-- Whenever build_array target n returns a result r, execute r legally with Push = [80,117,115,104] and Pop = [80,111,112] (the k-th Push appends k). For every integer v with 1 <= v <= target[len(target)-1], v is removed by a Pop exactly once if v is not an entry of target, and v is never removed by a Pop if v is an entry of target.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_10 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ∀ v : Int, 1 ≤ v → v ≤ (target.val[target.val.length - 1]'(by omega)).val →
      ((v ∈ targetVals target → popCount n.val (opsOf r) v = some 0) ∧
        (v ∉ targetVals target → popCount n.val (opsOf r) v = some 1)) := by
  sorry

theorem spec_10_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ∀ v : Int, 1 ≤ v → v ≤ (target.val[target.val.length - 1]'(by omega)).val →
      ((v ∈ targetVals target → popCount n.val (opsOf r) v = some 0) ∧
        (v ∉ targetVals target → popCount n.val (opsOf r) v = some 1))) := by
  sorry

/-- Whenever build_array target n returns a result r, execute r legally as above. For every k with 0 <= k < len(target), immediately before the unique Push operation that appends the value target[k], the stack from bottom to top is exactly [target[0], target[1], ..., target[k-1]] (the empty stack when k=0).
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_11 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ∀ (k : Nat) (hk : k < target.val.length),
      ∃ (p : Nat) (hp : p < (opsOf r).length),
        (opsOf r)[p]'hp = pushBytes ∧
        (((((opsOf r).take p).filter (fun op => op = pushBytes)).length : Int) + 1
            = (target.val[k]'hk).val) ∧
        stackAfter n.val (opsOf r) p = some ((targetVals target).take k) := by
  sorry

theorem spec_11_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ∀ (k : Nat) (hk : k < target.val.length),
      ∃ (p : Nat) (hp : p < (opsOf r).length),
        (opsOf r)[p]'hp = pushBytes ∧
        (((((opsOf r).take p).filter (fun op => op = pushBytes)).length : Int) + 1
            = (target.val[k]'hk).val) ∧
        stackAfter n.val (opsOf r) p = some ((targetVals target).take k)) := by
  sorry

/-- `StrictlyIncreasing` is the same as Mathlib's `SortedLT`. -/
theorem strictlyIncreasing_iff_sortedLT (l : List Int) :
    StrictlyIncreasing l ↔ l.SortedLT := by
  rw [List.sortedLT_iff_getElem_lt_getElem_of_lt]
  constructor
  · intro h i j hi hj hij
    exact h i j hij hj
  · intro h i j hij hj
    exact h hij

/-- Appending a value larger than every element of a strictly increasing list
keeps it strictly increasing. -/
theorem strictlyIncreasing_append_singleton (l : List Int) (x : Int)
    (hSI : StrictlyIncreasing l) (hlt : ∀ a ∈ l, a < x) :
    StrictlyIncreasing (l ++ [x]) := by
  rw [strictlyIncreasing_iff_sortedLT] at hSI ⊢
  have hc : (l ++ [x]) = l.concat x := (List.concat_eq_append).symm
  rw [hc, List.sortedLT_concat]
  exact ⟨hlt, hSI⟩

/-- A sublist of a strictly increasing list is strictly increasing. -/
theorem strictlyIncreasing_sublist {l m : List Int}
    (hSI : StrictlyIncreasing l) (hsub : List.Sublist m l) :
    StrictlyIncreasing m := by
  rw [strictlyIncreasing_iff_sortedLT] at hSI ⊢
  rw [List.sortedLT_iff_pairwise] at hSI ⊢
  exact hSI.sublist hsub

/-- One `step?` preserves the invariant: a strictly increasing stack whose
elements are all `≤ pushes` stays strictly increasing with all elements `≤ pushes`. -/
theorem step_preserves (stream : Int) (m : Machine) (op : List Std.U8)
    (hSI : StrictlyIncreasing m.stack)
    (hle : ∀ v ∈ m.stack, v ≤ m.pushes) :
    ∀ m', step? stream m op = some m' →
      StrictlyIncreasing m'.stack ∧ ∀ v ∈ m'.stack, v ≤ m'.pushes := by
  intro m' hstep
  unfold step? at hstep
  by_cases hpb : op = pushBytes
  · subst hpb
    rw [if_pos rfl] at hstep
    by_cases hbound : m.pushes + 1 ≤ stream
    · rw [if_pos hbound] at hstep
      rw [Option.some_inj] at hstep
      subst hstep
      dsimp only
      constructor
      · -- stack ++ [pushes+1] strictly increasing
        apply strictlyIncreasing_append_singleton m.stack (m.pushes + 1) hSI
        intro a ha
        have := hle a ha
        omega
      · intro v hv
        rw [List.mem_append] at hv
        rcases hv with hv | hv
        · have := hle v hv; omega
        · simp only [List.mem_singleton] at hv; omega
    · rw [if_neg hbound] at hstep; exact absurd hstep (by simp)
  · by_cases hpp : op = popBytes
    · subst hpp
      rw [if_neg hpb, if_pos rfl] at hstep
      -- need getLast? = some v
      cases hstack : m.stack.getLast? with
      | none => rw [hstack] at hstep; exact absurd hstep (by simp)
      | some v =>
        rw [hstack] at hstep
        simp only [Option.bind_some] at hstep
        rw [Option.some_inj] at hstep
        subst hstep
        constructor
        · -- dropLast sublist of stack
          exact strictlyIncreasing_sublist hSI (List.dropLast_sublist m.stack)
        · intro w hw
          have hmem : w ∈ m.stack := List.mem_of_mem_dropLast hw
          exact hle w hmem
    · rw [if_neg hpb, if_neg hpp] at hstep; exact absurd hstep (by simp)

/-- Any successful run from a machine with strictly increasing stack (all
elements `≤ pushes`) ends in a machine with strictly increasing stack whose
elements are all `≤ pushes`. -/
theorem foldl_none_eq_none (stream : Int) (ops : List (List Std.U8)) :
    List.foldl (fun acc op => acc.bind (fun m => step? stream m op)) none ops = none := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons, Option.bind_none]
    exact ih

theorem exec_preserves (stream : Int) :
    ∀ (ops : List (List Std.U8)) (m : Machine),
      StrictlyIncreasing m.stack → (∀ v ∈ m.stack, v ≤ m.pushes) →
      ∀ m', exec stream ops m = some m' →
        StrictlyIncreasing m'.stack ∧ ∀ v ∈ m'.stack, v ≤ m'.pushes := by
  intro ops
  induction ops with
  | nil =>
    intro m hSI hle m' heq
    simp only [exec, List.foldl_nil] at heq
    rw [Option.some_inj] at heq
    subst heq
    exact ⟨hSI, hle⟩
  | cons op rest ih =>
    intro m hSI hle m' heq
    simp only [exec, List.foldl_cons] at heq
    -- heq : foldl ... (some m).bind (step op) rest = some m'
    have hbind : (some m).bind (fun m => step? stream m op) = step? stream m op := rfl
    rw [hbind] at heq
    cases hstep : step? stream m op with
    | none =>
      rw [hstep] at heq
      rw [foldl_none_eq_none] at heq
      exact absurd heq (by simp)
    | some m1 =>
      rw [hstep] at heq
      -- heq : foldl f (some m1) rest = some m', i.e. exec stream rest (some m1) = some m'
      have hinv1 : StrictlyIncreasing m1.stack ∧ ∀ v ∈ m1.stack, v ≤ m1.pushes :=
        step_preserves stream m op hSI hle m1 hstep
      exact ih m1 hinv1.1 hinv1.2 m' heq

/-- Whenever build_array target n returns a result r, execute any prefix of r legally under the Push/Pop interpretation (the k-th Push appends k). After that prefix, the stack elements from bottom to top are strictly increasing; the empty stack is vacuously strictly increasing.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_12 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ∀ (k : Nat), k ≤ (opsOf r).length →
      ∀ s : List Int, stackAfter n.val (opsOf r) k = some s → StrictlyIncreasing s := by
  intro k hk s hs
  unfold stackAfter finalStack run at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨m, hm, hms⟩ := hs
  have hinit : StrictlyIncreasing Machine.init.stack ∧
      ∀ v ∈ Machine.init.stack, v ≤ Machine.init.pushes := by
    constructor
    · intro i j hij hj; simp only [Machine.init, List.length_nil] at hj; omega
    · intro v hv; simp only [Machine.init, List.mem_nil_iff] at hv
  have := exec_preserves n.val ((opsOf r).take k) Machine.init hinit.1 hinit.2 m hm
  rw [hms] at this
  exact this.1

theorem spec_12_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ∀ (k : Nat), k ≤ (opsOf r).length →
      ∀ s : List Int, stackAfter n.val (opsOf r) k = some s → StrictlyIncreasing s) := by
  sorry

/-- Whenever build_array target n returns a result r, the number of operations in r is exactly 2*target[len(target)-1] - len(target).
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_13 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    ((opsOf r).length : Int)
      = 2 * (target.val[target.val.length - 1]'(by omega)).val - (target.val.length : Int) := by
  sorry

theorem spec_13_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), ((opsOf r).length : Int)
      = 2 * (target.val[target.val.length - 1]'(by omega)).val - (target.val.length : Int)) := by
  sorry

/-- Whenever build_array target n returns a result r, every Push in r appends some integer v with 1 <= v <= target[len(target)-1]. Consequently, for every integer n' with target[len(target)-1] <= n', the same r is still a legal operation sequence that first builds target against the stream 1,2,...,n'.
  Preconditions: target is a list with 1 <= len(target) <= 100; 1 <= n <= 100; for every i with 0 <= i < len(target), 1 <= target[i] <= n; and target is strictly increasing (for every i,j with 0 <= i < j < len(target), target[i] < target[j]). -/
theorem spec_14 (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r) :
    (∀ k, k ≤ (opsOf r).length →
        ((((opsOf r).take k).filter (fun op => op = pushBytes)).length : Int)
          ≤ (target.val[target.val.length - 1]'(by omega)).val) ∧
      (∀ n' : Int, (target.val[target.val.length - 1]'(by omega)).val ≤ n' →
        (∃ m : Machine, run n' (opsOf r) = some m ∧ m.stack = targetVals target) ∧
        (∀ k, k < (opsOf r).length →
          stackAfter n' (opsOf r) k ≠ some (targetVals target))) := by
  sorry

theorem spec_14_neg :
    ¬ (∀ (target : Slice Std.I64) (n : Std.I64)
    (hlen_lb : 1 ≤ target.val.length) (hlen_ub : target.val.length ≤ 100)
    (hn_lb : 1 ≤ n.val) (hn_ub : n.val ≤ 100)
    (hrange : ∀ (i : Nat) (hi : i < target.val.length),
      1 ≤ (target.val[i]'hi).val ∧ (target.val[i]'hi).val ≤ n.val)
    (hsorted : StrictlyIncreasing (targetVals target))
    (r : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (hres : Aegis.BuildArray.build_array target n = ok r), (∀ k, k ≤ (opsOf r).length →
        ((((opsOf r).take k).filter (fun op => op = pushBytes)).length : Int)
          ≤ (target.val[target.val.length - 1]'(by omega)).val) ∧
      (∀ n' : Int, (target.val[target.val.length - 1]'(by omega)).val ≤ n' →
        (∃ m : Machine, run n' (opsOf r) = some m ∧ m.stack = targetVals target) ∧
        (∀ k, k < (opsOf r).length →
          stackAfter n' (opsOf r) k ≠ some (targetVals target)))) := by
  sorry

end AegisSpec.BuildArray
