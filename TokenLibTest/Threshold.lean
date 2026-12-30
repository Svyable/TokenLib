-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Threshold

namespace TokenLibTest.Threshold

open TokenLib TokenLib.Threshold

def demo : TripleContext Nat where
  first := 10
  second := 20
  third := 30
  distinct := by decide
  value := valuation 0 0 0 0 4 4 4 9
  target := 7

theorem raw_negative_indicator_unit :
    tripleWeight demo.value = -3 ∧
      tripleWeight (indicator demo.value demo.target) = 1 ∧
      (indicatorToken Nat).check demo = true := by decide

theorem endpoint_controls :
    (robustToken Nat 2).check demo = true ∧
      (robustToken Nat 3).check demo = false ∧
      (robustToken Nat 2).check (shift (-1) demo) = false ∧
      (robustToken Nat 2).check (shift 1 demo) = false := by decide

theorem attained : Robust demo.value demo.target 2 :=
  (robustToken_iff demo 2).mp endpoint_controls.1

theorem no_retargeting : ¬ ∃ t, Robust demo.value t 3 := by
  rw [robust_exists_iff]
  decide

/-- Every nonempty coalition qualifies, yet the indicator coefficient is one. -/
theorem indicator_alone_fails :
    let v := valuation 0 1 1 1 1 1 1 1
    tripleWeight (indicator v 1) = 1 ∧ ¬ Trilock v 1 := by decide

end TokenLibTest.Threshold
