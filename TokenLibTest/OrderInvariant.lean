/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.OrderInvariant

/-! # Exact synthetic controls for positional and permutation semantics -/

namespace TokenLibTest.OrderInvariant

open TokenLib

/-- A valuation that distinguishes ordered lists. -/
def orderedPairValue (xs : List Nat) : Int :=
  if xs = [1,2] then 1 else 0

/-- Without the order-invariance hypothesis, even swapping two occurrences
can change the weight. -/
theorem ordered_weight_falsifier :
    finiteWeight [1,2] orderedPairValue = 1 ∧
      finiteWeight [2,1] orderedPairValue = 0 := by decide

/-- This falsifier really fails the required valuation hypothesis. -/
theorem ordered_not_invariant : ¬ TokenLib.OrderInvariant orderedPairValue := by
  intro h
  have he : orderedPairValue [1,2] = orderedPairValue [2,1] :=
    h (List.Perm.swap 2 1 [])
  simp [orderedPairValue] at he

/-- A set-like valuation counting whether object one occurs at least once. -/
def membershipValue (xs : List Nat) : Int :=
  if xs.contains 1 then 1 else 0

theorem membership_invariant : TokenLib.OrderInvariant membershipValue := by
  intro xs ys h
  unfold membershipValue
  rw [h.contains_eq]

/-- Repeated occurrences do not invalidate permutation invariance. -/
theorem repeated_permutation :
    finiteWeight [1,2,1] membershipValue = finiteWeight [2,1,1] membershipValue :=
  finiteWeight_perm (List.Perm.swap 2 1 [1]) membershipValue membership_invariant

/-- Even a set-like valuation has a non-singleton positional weight for two
copies of an object. Silently collapsing duplicates changes the coefficient. -/
theorem duplicate_collapse_falsifier :
    finiteWeight [1,1] membershipValue = -1 ∧
      finiteWeight [1] membershipValue = 1 := by decide

/-- Positional subsequences retain both occurrences of the one-element list. -/
theorem duplicate_subsets_retained :
    positionalSubsets [1,1] = [[], [1], [1], [1,1]] := by decide

/-- Summing with multiplicity reconstructs the value despite the negative
duplicate interaction. -/
theorem duplicate_reconstruction :
    ((positionalSubsets [1,1]).map (fun s => finiteWeight s membershipValue)).sum = 1 :=
  (reconstruct_positional [1,1] membershipValue).trans (by decide)

/-- Reconstruction needs no order-invariance hypothesis. -/
theorem ordered_reconstruction :
    ((positionalSubsets [1,2]).map (fun s => finiteWeight s orderedPairValue)).sum = 1 :=
  (reconstruct_positional [1,2] orderedPairValue).trans (by decide)

end TokenLibTest.OrderInvariant
