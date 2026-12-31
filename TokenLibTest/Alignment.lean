-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Alignment

namespace TokenLibTest.Alignment
open TokenLib.Alignment

/-- Swapping the two hidden labels preserves the uniform enumeration. -/
theorem two_world_swap :
    ([false, true] : List Bool).countP (fun h ↦ decide (h = false)) =
      ([false, true] : List Bool).countP (fun h ↦ decide (h = true)) := by
  apply fiber_count_eq_of_relabeling [false, true] id false true not
  · exact List.Perm.swap false true []
  · intro h _
    cases h <;> decide

theorem two_world_topk :
    ([false, true] : List Bool).countP (fun h ↦ decide (h ∈ ([false, true] : List Bool).take 1))
      = 1 := by decide

theorem ten_entity_answer_block :
    (List.range 10).countP (fun _ ↦ true) = 10 ∧
      (List.range 10).countP (fun e ↦ decide (e = 0)) = 1 := by decide

theorem answer_class_counts :
    bestAnswer (List.range 5) (fun x ↦ x % 2) [0,1] = 3 := by decide

theorem nonuniform_hidden_falsifier :
    ([false, false, true] : List Bool).countP (fun h ↦ decide (h = false)) ≠
      ([false, false, true] : List Bool).countP (fun h ↦ decide (h = true)) := by decide

end TokenLibTest.Alignment
