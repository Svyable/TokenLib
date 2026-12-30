-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.PrefixBudget

/-!
# Synthetic prefix fixture v1

Original 0BSD fixture. Text scalars U+0065 U+0301 U+0078 U+0079.
The supplied cuts treat the first two scalars as one grapheme.
No external segmentation data or model tokenizer is used.
-/

namespace TokenLibTest.PrefixBudget

open TokenLib.PrefixBudget

def cuts : List Nat := [0, 2, 3, 4]

def cost : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 1
  | _ => 4

/-- Stopping at the first overspend would return zero instead of three. -/
theorem early_stop_fails :
    longest cost 1 [0, 2] = 0 ∧ cost 2 > 1 ∧ longest cost 1 cuts = 3 := by
  decide

/-- An extra cheap scalar cut would split the supplied first grapheme. -/
theorem illegal_scalar_cut :
    longest cost 0 [0, 1, 2, 3, 4] = 1 ∧ longest cost 0 cuts = 0 := by
  decide

theorem exact_frontier : frontier cost cuts = [3, 4] := by decide

def compressed : Compression where
  cost := cost
  cuts := cuts
  kept := [3, 4]
  sub := by
    intro k hk
    simp at hk
    rcases hk with rfl | rfl <;> decide

def missingWinner : Compression where
  cost := cost
  cuts := cuts
  kept := [4]
  sub := by
    intro k hk
    simp at hk
    subst k
    decide

theorem accepts_compression : losslessToken.check compressed = true := by decide

theorem all_budgets : losslessToken.meaning compressed :=
  (losslessToken.correct compressed).mp accepts_compression

theorem rejects_missing_winner :
    losslessToken.check missingWinner = false ∧ longest cost 1 [4] = 0 := by
  decide

end TokenLibTest.PrefixBudget
