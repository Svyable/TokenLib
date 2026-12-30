-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Multiplicity

/-! # Synthetic sparse multiplicity controls -/

namespace TokenLibTest.Multiplicity

open TokenLib TokenLib.Multiplicity

def input : List Nat := [1, 2, 1, 2]

/-- Three increasing pairs spell [1, 2], but only one spells [2, 1]. -/
theorem order_matters :
    count input [1, 2] = 3 ∧ count input [2, 1] = 1 ∧ count input [1, 1, 1] = 0 := by
  decide

def rows : List (List Nat × Int) :=
  [([], 5), ([1, 2], 7), ([1, 2], -3), ([2, 1], -2), ([9], 100)]

/-- Baseline five, three copies of four, one copy of minus two. -/
theorem repeated_rows :
    lookup rows [1, 2] = 4 ∧ total input rows = 15 ∧
    positionalSum input (lookup rows) = 15 := by
  rw [sum_lookup]
  decide

/-- One unit of unknown coefficient at a key occurring three times
forces two units of integer tolerance. -/
theorem sharp_tolerance (tol : Int) :
    (∃ estimate : Int, ∀ v,
      Sparse.Compatible input (lookup []) (lookup [([1, 2], 1)]) v →
        estimate - tol ≤ v input ∧ v input ≤ estimate + tol) ↔ 2 ≤ tol := by
  have h : ∀ s : List Nat, s.Sublist input → lookup [] s ≤ lookup [([1, 2], 1)] s := by
    intro s _
    simp only [lookup]
    split <;> decide
  rw [minimax_rows [] [([1, 2], 1)] h tol]
  have exactRadius : (total input [([1, 2], 1)] - total input [] + 1) / 2 = 2 := by
    decide
  rw [exactRadius]

end TokenLibTest.Multiplicity
