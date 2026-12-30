-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ScriptCodec

/-! # Actual spellings and rejection controls for the compact script alphabet -/

namespace TokenLibTest.ScriptCodec

open TokenLib.ScriptCodec

theorem chemistry :
    raise? .sub "12" = some "₁₂" ∧ lower? .sup "²⁺" = some "2+" ∧
    raise? .sup "(−1)" = some "⁽⁻¹⁾" := by
  decide +kernel

theorem mixed :
    decode ['ᵢ', '₊', '₁', 'ⁿ', '⁻', '²'] = some
      [(.sub, 'i'), (.sub, '+'), (.sub, '1'), (.sup, 'n'), (.sup, '−'), (.sup, '2')] ∧
    lower? .sub "ᵢⁿ" = none ∧ lower? .sup "ᵢⁿ" = none := by
  decide +kernel

/-- Latin q uses a supplementary scalar. Greek ρ and Latin p differ. -/
theorem letters :
    pack (.sup, 'q') = some (Char.ofNat 0x107a5) ∧
    raise? .sub "βρφχ" = some "ᵦᵨᵩᵪ" ∧ pack (.sub, 'p') = some 'ₚ' ∧
    pack (.sup, 'γ') = some 'ᵞ' ∧ pack (.sup, 'ɣ') = some 'ˠ' := by
  decide +kernel

/-- Unicode 18 includes new subscript w, y and z, plus superscript S. -/
theorem extended_alphabet :
    raise? .sub "wyz" = some "₝₞₟" ∧ pack (.sup, 'S') = some '꟱' ∧
    pack (.sup, '一') = some '㆒' ∧ unpack '𞁭' = some (.sup, 'ұ') ∧
    unpack '𞁪' = some (.sub, 'џ') := by
  decide +kernel

/-- The codec must reject the other spellings even if a normalizer folds them. -/
theorem aliases :
    raise? .sup "aoɜ" = some "ᵃᵒᶟ" ∧
    unpack 'ª' = none ∧ unpack 'º' = none ∧ unpack 'ᵌ' = none ∧
    unpack '™' = none ∧ unpack '℠' = none ∧ unpack '🅪' = none ∧
    unpack '🅫' = none ∧ unpack '🅬' = none := by
  decide +kernel

theorem strict :
    raise? .sup "-2" = none ∧ raise? .sup "−2" = some "⁻²" ∧
    raise? .sub "2b" = none ∧ lower? .sup "²!" = none ∧
    lower? .sub "₂" = some "2" ∧ raise? .sup "" = some "" ∧ decode [] = some [] := by
  decide +kernel

/-- At length 82, even one missing metadata value is fatal in the worst case.
The proof never constructs the exponentially large list of possible values. -/
theorem metadata_82 :
    let feasible := fun budget : Nat =>
      ∃ (α : Type) (states : List α), ∃ code restore,
        states.length ≤ budget ∧ Recovers 82 states code restore
    ¬ feasible 4835703278458516698824703 ∧ feasible 4835703278458516698824704 := by
  simp only [metadata_budget_iff]
  decide +kernel

end TokenLibTest.ScriptCodec
