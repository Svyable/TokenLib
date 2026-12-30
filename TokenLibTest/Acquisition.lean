-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Acquisition

namespace TokenLibTest.Acquisition

open TokenLib TokenLib.Acquisition

def low (_ : List Nat) : Int := 0

def high (s : List Nat) : Int :=
  if s = [1] then 5 else if s = [2] then 8 else if s = [1,2] then 4 else 0

theorem ordered (s : List Nat) : low s ≤ high s := by
  unfold low high
  split
  · decide
  · split
    · decide
    · split <;> decide

def menu : List (List (List Nat)) := [[], [[1]], [[2]], [[1,2]]]

def requests : List (List Nat) := [[1,1], [1,2]]

/-- Reading [2] instead of [1] leaves widths 10 and 9. Querying [1] would
leave widths 0 and 12. The optimum uniform integer error is five. -/
theorem optimal_plan :
    Reliable low high (fun ks => ks ∈ menu) (fun xs => xs ∈ requests)
      (fun _ => 5) (survey [[2]] (midpoint low high [[2]])) := by
  apply sufficient
  · decide
  · intro xs hx
    simp [requests] at hx
    rcases hx with rfl | rfl <;> decide

theorem adaptive_four_impossible :
    ¬ ∃ p, Reliable low high (fun ks => ks ∈ menu) (fun xs => xs ∈ requests)
      (fun _ => 4) p := by
  rw [← feasible_iff ordered]
  decide

theorem multiplicity_matters :
    width low high [] [1,1] = 10 ∧ width low high [[1]] [1,1] = 0 ∧
      width low high [[1], [1]] [1,2] = 12 := by decide

end TokenLibTest.Acquisition
