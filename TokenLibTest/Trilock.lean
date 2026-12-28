/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.Trilock

/-! # TRILOCK exact and disconfirming synthetic examples -/

namespace TokenLibTest.Trilock

open TokenLib

/-- Pure three-object effect, all lower-order coalition values zero. -/
def pureTriple : TripleValuation := valuation 0 0 0 0 0 0 0 3

/-- Same proper coalition values, but no value from combining all three roles. -/
def noTriple : TripleValuation := valuation 0 0 0 0 0 0 0 0

/-- Pairwise complementarities and negative third-order interaction. -/
def negativeThird : TripleValuation := valuation 0 0 0 0 1 1 1 2

/-- A positive third-order interaction despite an already sufficient singleton. -/
def enoughSingle : TripleValuation := valuation 0 1 0 0 1 1 0 2

/-- Exact, typed dictionary entry for three explicitly distinct objects. -/
def context : TripleContext Nat :=
  { first := 10
    second := 20
    third := 30
    distinct := by decide
    value := pureTriple
    target := 2 }

/-- The executable dictionary entry accepts the target lock. -/
theorem typed_token_check :
    (trilockToken Nat).check context = true := by decide

/-- The acceptance is a theorem in the entry's typed meaning, not a tokenizer code. -/
theorem typed_token_meaning : (trilockToken Nat).meaning context :=
  ((trilockToken Nat).correct context).mp typed_token_check

/-- The third-order coefficient in the pure case is exactly three. -/
theorem pure_weight : tripleWeight pureTriple = 3 := by decide

/-- Proper coalition observations, including every singleton and pair, coincide. -/
theorem same_proper_values :
    ∀ s : TripleCoalition, s ≠ .abc → pureTriple s = noTriple s := by
  intro s hs
  cases s <;> simp [pureTriple, noTriple, valuation] at *

/-- Identical lower-order observations fail to determine the target lock. -/
theorem proper_agreement_not_lock_agreement :
    Trilock pureTriple 2 ∧ ¬ Trilock noTriple 2 := by decide

/-- Even monotonic valuations can have a target lock and negative Möbius interaction. -/
theorem negative_weight_lock :
    MonotoneValuation negativeThird ∧ Trilock negativeThird 2 ∧
      tripleWeight negativeThird = -1 := by
  refine ⟨?_, by decide, by decide⟩
  intro x y
  cases x <;> cases y <;> decide

/-- A positive interaction alone does not imply a three-object lock. -/
theorem positive_weight_not_lock :
    0 < tripleWeight enoughSingle ∧ ¬ Trilock enoughSingle 1 := by decide

/-- Exactly reaching the target counts, but an exactly reaching proper subset disqualifies. -/
theorem threshold_boundary :
    Trilock pureTriple 3 ∧ ¬ Trilock pureTriple 4 ∧ ¬ Trilock pureTriple 0 := by decide

/-- Empty coalition must also fail, even when every nonempty proper coalition is below target. -/
theorem empty_coalition_falsifier :
    ¬ Trilock (valuation 2 0 0 0 0 0 0 3) 1 := by decide

/-- Arbitrary finite family computation can detect a pure fourth-order interaction.
For this positional evaluation, only the full four-object list has value seven. -/
theorem fourth_order_weight :
    finiteWeight [1,2,3,4] (fun xs : List Nat => if xs.length = 4 then 7 else 0) = 7 :=
  by decide

/-- Repeated values are not automatically interpreted as distinct objects by the typed context. -/
theorem aliased_roles_impossible :
    ¬ ∃ ctx : TripleContext Nat, ctx.first = ctx.second := by
  rintro ⟨ctx, h⟩
  exact ctx.distinct.1 h

end TokenLibTest.Trilock
