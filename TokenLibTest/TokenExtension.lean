-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.TokenExtension

/-! # Synthetic ID streams with overlap, aliases and a serialization collision -/

namespace TokenLibTest.TokenExtension

open TokenLib.TokenExtension

/-- ID 3 aliases ID 1, and ID 4 is already a literal. -/
def book : Book Nat Nat
  | 0 => (10, [11, 12])
  | 1 => (10, [11])
  | 2 => (12, [13, 14])
  | 3 => (10, [11])
  | _ => (10, [])

def ids : List Nat := [0, 1, 2, 3, 4]

def input : List Nat := [10, 11, 12, 13, 14]

/-- The locally longest first match costs three. Two shorter pieces win. -/
theorem longest_match_fails :
    expand book [.inr 0, .inl 13, .inl 14] = input ∧
      encode book ids input = [.inr 1, .inr 2] ∧
      savings book (encode book ids input) = 3 := by decide

theorem old_only : encode book [] input = input.map Sum.inl := by decide

theorem disabled_alias : encode book [3, 2] input = [.inr 3, .inr 2] := by decide

theorem empty : encode book ids [] = [] := by decide

theorem redundant_rows : (dominanceToken book).check (ids, [0, 1, 2]) = true := by decide

theorem every_input (xs : List Nat) :
    (encode book [0, 1, 2] xs).length = (encode book ids xs).length := by
  apply (prune_iff book ids [0, 1, 2] (by simp [ids])).mpr
  apply (dominates_iff book ids [0, 1, 2]).mp
  exact ((dominanceToken book).correct _).mp redundant_rows

theorem lost_row :
    (dominanceToken book).check (ids, [0, 2]) = false ∧
      (encode book [0, 2] [10, 11]).length = 2 ∧
      (encode book ids [10, 11]).length = 1 := by decide

theorem overlap :
    let aa : Book Nat Unit := fun _ => (7, [7])
    (encode aa [()] [7, 7, 7, 7, 7]).length = 3 := by decide

/-- Forgetting the tag identifies literal ID 0 with the three-ID phrase 0. -/
theorem untagged_impossible :
    ¬ ∃ read : List Nat → List Nat, ∀ zs, Allowed ids zs →
      read (zs.map (Sum.elim id id)) = expand book zs := by
  rintro ⟨read, ok⟩
  have h := collision book ids (Sum.elim id id) read ok 0 (by decide) 0 rfl
  exact (by decide : word book (.inr 0) ≠ [0]) h

end TokenLibTest.TokenExtension
