-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.VocabularyCapacity

/-! # A synthetic reversible vocabulary with one unusable singleton ID -/

namespace TokenLibTest.VocabularyCapacity

open TokenLib.VocabularyCapacity

def enc (c : Char) : List Nat :=
  if c = 'A' then [0] else if c = '¢' then [2] else [1, 0]

def dec : List Nat → Option Char
  | [0] => some 'A'
  | [2] => some '¢'
  | [1, 0] => some '£'
  | _ => none

def sample : Inventory Char Nat where
  inputs := ['A', '¢', '£']
  enc := enc
  dec := dec
  ids := [0, 1, 2]
  excluded := [1]
  distinct := by decide
  nonempty := by
    intro x _
    unfold enc
    split
    · decide
    · split <;> decide
  roundtrip := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl <;> decide
  uniqueIds := by decide
  uniqueExcluded := by decide
  subset := by
    intro i hi
    have h := List.mem_singleton.mp hi
    subst i
    decide
  valid := by
    intro x _ i hi
    unfold enc at hi
    split at hi
    · cases hi
      decide
    · split at hi
      · cases hi
        decide
      · cases hi

theorem within_sequence :
    1 ∈ enc '£' ∧ dec [1] = none ∧ used enc sample.inputs = [0, 2] ∧
    splitInputs enc sample.inputs = ['£'] := by
  decide

theorem sharp :
    ∀ i ∈ sample.ids, i ∉ sample.excluded →
      ∃ c ∈ sample.inputs, sample.enc c = [i] :=
  (tight_iff sample).mp (by decide)

/-- Ignoring exclusions still gives a valid bound, but loses one unit. -/
def loose : Inventory Char Nat :=
  { sample with
    excluded := []
    uniqueExcluded := List.nodup_nil
    subset := by simp
    valid := by
      intro x hx i hi
      exact ⟨(sample.valid x hx i hi).1, List.not_mem_nil⟩ }

theorem slack :
    loose.inputs.length + loose.excluded.length <
      (splitInputs loose.enc loose.inputs).length + loose.ids.length := by
  decide

end TokenLibTest.VocabularyCapacity
