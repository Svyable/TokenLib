/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.Trilock

/-!
# Order invariance and positional interaction weights

The existing finite difference weight is positional: repeated occurrences in
a list need not denote distinct objects. In this module, an explicit order
invariance assumption lets us identify lists related by permutation. It does
not identify lists obtained by deleting repeated occurrences.

We prove that directional difference preserves this assumption, that two
such differences commute, and that the existing finite weight is invariant
under permutations. A separate reconstruction theorem sums weights over all
positional subsequences, retaining multiplicity and preserving order within
each subsequence. Reconstruction does not require order invariance.

These are finite algebraic statements about a supplied integer valuation,
not claims about language model token IDs, learned token weights or semantics
in the absence of a specified valuation.
-/

namespace TokenLib

/-- A list valuation is order-invariant if permutations preserve its value.
The assumption makes no assertion about duplicate deletion. -/
def OrderInvariant {α : Type} (v : List α → Int) : Prop :=
  ∀ {xs ys : List α}, xs.Perm ys → v xs = v ys

/-- The directional difference for adding a single occurrence at the front. -/
def directionalDifference {α : Type} (x : α) (v : List α → Int) : List α → Int :=
  fun s => v (x :: s) - v s

/-- The existing recursive finite weight is iteration of directional differences. -/
theorem finiteWeight_cons_difference {α : Type} (x : α) (xs : List α)
    (v : List α → Int) :
    finiteWeight (x :: xs) v = finiteWeight xs (directionalDifference x v) := rfl

/-- Taking a difference preserves permutation invariance of the remaining list. -/
theorem directionalDifference_orderInvariant {α : Type} (x : α)
    {v : List α → Int} (hv : OrderInvariant v) :
    OrderInvariant (directionalDifference x v) := by
  intro xs ys h
  unfold directionalDifference
  rw [hv (h.cons x), hv h]

/-- Two occurrence differences commute when the underlying valuation ignores order. -/
theorem directionalDifference_commute {α : Type} (x y : α)
    {v : List α → Int} (hv : OrderInvariant v) :
    directionalDifference x (directionalDifference y v) =
      directionalDifference y (directionalDifference x v) := by
  funext s
  have hxy : v (y :: x :: s) = v (x :: y :: s) := hv (List.Perm.swap x y s)
  unfold directionalDifference
  rw [hxy]
  omega

/-- Exact permutation invariance, including lists with repeated occurrences.
No duplicate-free assumption is needed, but the permutations retain multiplicity. -/
theorem finiteWeight_perm {α : Type} {xs ys : List α} (h : xs.Perm ys)
    (v : List α → Int) (hv : OrderInvariant v) :
    finiteWeight xs v = finiteWeight ys v := by
  induction h generalizing v with
  | nil => rfl
  | cons x _ ih =>
    exact ih (directionalDifference x v) (directionalDifference_orderInvariant x hv)
  | swap x y l =>
    change finiteWeight l (directionalDifference x (directionalDifference y v)) =
      finiteWeight l (directionalDifference y (directionalDifference x v))
    rw [directionalDifference_commute x y hv]
  | trans _ _ ih₁ ih₂ =>
    exact (ih₁ v hv).trans (ih₂ v hv)

/-- The interaction-weight operator sends order-invariant valuations to
order-invariant valuations. -/
theorem finiteWeight_orderInvariant {α : Type} {v : List α → Int}
    (hv : OrderInvariant v) : OrderInvariant (fun xs => finiteWeight xs v) := by
  intro xs ys h
  exact finiteWeight_perm h v hv

/-- All positional subsequences, retaining multiplicity. The two branches at
each occurrence omit or include it. This is not enumeration of distinct sets. -/
def positionalSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let ss := positionalSubsets xs
    ss ++ ss.map (fun s => x :: s)

/-- Every supplied list valuation is reconstructed by summing the finite
interaction weights of all positional subsequences. This identity also holds
for ordered valuations and repeated occurrences; counting the same resulting
subsequence more than once is load-bearing. -/
theorem reconstruct_positional {α : Type} (xs : List α) (v : List α → Int) :
    ((positionalSubsets xs).map (fun s => finiteWeight s v)).sum = v xs := by
  induction xs generalizing v with
  | nil => simp [positionalSubsets, finiteWeight]
  | cons x xs ih =>
    simp only [positionalSubsets, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    change ((positionalSubsets xs).map (fun s => finiteWeight s v)).sum +
      ((positionalSubsets xs).map (fun s => finiteWeight s (directionalDifference x v))).sum =
        v (x :: xs)
    rw [ih v, ih (directionalDifference x v)]
    unfold directionalDifference
    omega

end TokenLib
