-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Sparse

/-!
# Multiplicity-weighted sparse interaction tables

Each key is an ordered sublist. Repeated rows add their coefficients at that
key. Distinct embeddings into the input contribute separately. The recurrence
can be memoized by pairs of suffixes, but the definition below is recursive
and makes no runtime bound for evaluation without caching.
-/

namespace TokenLib.Multiplicity

variable {α : Type}

theorem sum_zero (xs : List α) : positionalSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => simp [positionalSum, positionalSubsets]
  | cons x xs ih =>
    simp only [positionalSum_cons, ih, Int.add_zero]

variable [DecidableEq α]

/-- Either skip the first position or consume it as a matching key head.
There is exactly one way to embed an empty key. -/
def count : List α → List α → Nat
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: xs, [] => count xs []
  | x :: xs, y :: ys =>
    count xs (y :: ys) + if x = y then count xs ys else 0

theorem count_empty (xs : List α) : count xs [] = 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- One coefficient contributes once for every increasing choice of positions
spelling its key, including choices with identical resulting lists. -/
theorem sum_single (xs key : List α) (a : Int) :
    positionalSum xs (fun s => if s = key then a else 0) =
      (count xs key : Int) * a := by
  induction xs generalizing key with
  | nil => cases key <;> simp [positionalSum, positionalSubsets, count]
  | cons x xs ih =>
    rw [positionalSum_cons, ih key]
    cases key with
    | nil => simp [count, sum_zero]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [count, ih, Int.add_mul]
      · simp [count, h, sum_zero]

/-- Sum all matching rows. An absent key has coefficient zero. -/
def lookup : List (List α × Int) → Sparse.Table α
  | [] => fun _ => 0
  | (key, a) :: rows => fun s => (if s = key then a else 0) + lookup rows s

/-- A finite dot product over the supplied rows. -/
def total (xs : List α) (rows : List (List α × Int)) : Int :=
  (rows.map fun row => (count xs row.1 : Int) * row.2).sum

theorem sum_lookup (xs : List α) (rows : List (List α × Int)) :
    positionalSum xs (lookup rows) = total xs rows := by
  induction rows with
  | nil => exact sum_zero xs
  | cons row rows ih =>
    rcases row with ⟨key, a⟩
    rw [lookup, Sparse.sum_add xs (fun s => if s = key then a else 0) (lookup rows),
      sum_single, ih]
    simp [total]

/-- Evaluate the sharp uniform tolerance using only the two sparse dot products.
Local compatibility still quantifies over every sublist of the supplied input. -/
theorem minimax_rows {xs : List α} (lo hi : List (List α × Int))
    (h : ∀ s : List α, s.Sublist xs → lookup lo s ≤ lookup hi s) (tol : Int) :
    (∃ estimate : Int, ∀ v, Sparse.Compatible xs (lookup lo) (lookup hi) v →
      estimate - tol ≤ v xs ∧ v xs ≤ estimate + tol) ↔
    (total xs hi - total xs lo + 1) / 2 ≤ tol := by
  rw [Sparse.minimax h tol, sum_lookup, sum_lookup]

end TokenLib.Multiplicity
