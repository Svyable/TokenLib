/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.InteractionAudit

/-! # Exact support, null-role and inverse reconstruction controls -/

namespace TokenLibTest.SetPositionalSeam

open TokenLib

/-- A pure two-symbol interaction on support, independent of occurrence count. -/
def pairSupportValue (xs : List Nat) : Int :=
  if 1 ∈ xs ∧ 2 ∈ xs then 3 else 0

theorem pairSupportValue_invariant : SupportInvariant pairSupportValue := by
  intro xs ys h
  simp only [pairSupportValue, h 1, h 2]

/-- The support checker distinguishes a repeated presentation from a missing symbol. -/
theorem supportCheck_control :
    sameSupportCheck [1, 2, 1] [2, 1] = true ∧
    sameSupportCheck [1, 2, 1] [1, 3] = false := by decide

/-- One duplicate negates the pair interaction and two restore its sign. -/
theorem excess_sign_control :
    finiteWeight [1, 2, 1] pairSupportValue = -3 ∧
    finiteWeight [1, 2, 1, 2] pairSupportValue = 3 ∧
    supportWeight [1, 2, 1, 2] pairSupportValue = 3 := by decide

/-- Signed grouping restores one copy of each supported interaction class, not
one copy of every positional representative. An absent class contributes zero. -/
theorem class_grouping_control :
    positionalSum [1, 2, 1] (supportClassWeight [1, 2] pairSupportValue) = 3 ∧
    positionalSum [1, 2, 1] (supportClassWeight [1, 3] pairSupportValue) = 0 := by decide

/-- An order-invariant but multiplicity-sensitive valuation. -/
def lengthValue (xs : List Nat) : Int := Int.ofNat xs.length

theorem lengthValue_orderInvariant : OrderInvariant lengthValue := by
  intro xs ys h
  exact congrArg Int.ofNat h.length_eq

/-- Order invariance alone does not imply the duplicate sign law. -/
theorem support_premise_falsifier :
    finiteWeight [1, 1] lengthValue = 0 ∧
    supportWeight [1, 1] lengthValue = 1 ∧
    ¬ SupportInvariant lengthValue := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have he := h (sameSupport_repeat (show 1 ∈ ([1] : List Nat) from by decide))
  simp [lengthValue] at he

/-- An irrelevant role has every interaction containing it equal to zero. -/
theorem null_role_control : ∀ xs, 3 ∈ xs → finiteWeight xs pairSupportValue = 0 := by
  apply (nullRole_iff_zero_interactions 3 pairSupportValue
    pairSupportValue_invariant.orderInvariant).mp
  intro s
  simp [pairSupportValue, List.mem_cons]

/-- Leading ones are ignored, but an internal one after a two changes the valuation. -/
def leadingNullValue : List Nat → Int
  | [] => 0
  | x :: xs => if x = 1 then leadingNullValue xs else
      if x = 2 ∧ xs = [1] then 1 else 0

/-- Without order invariance a front-null role can still have a nonzero
interaction at another position. -/
theorem null_role_order_falsifier :
    NullRole 1 leadingNullValue ∧ finiteWeight [2, 1] leadingNullValue = 1 := by
  exact ⟨fun s => by simp [leadingNullValue], by decide⟩

/-- A signed table whose baseline and singleton cancel on one tested full list. -/
def wrongTable (xs : List Nat) : Int :=
  if xs = [] then 1 else if xs = [1] then -1 else 0

/-- Agreement on one reconstructed total is not a complete interaction audit. -/
theorem total_only_falsifier :
    valuationFromInteractions wrongTable [1] = 0 ∧
    valuationFromInteractions wrongTable [] ≠ 0 ∧ wrongTable [] ≠ 0 := by decide

/-- Reverse extraction preserves a negative coefficient in the supplied table. -/
theorem reverse_reconstruction_control :
    finiteWeight [1] (valuationFromInteractions wrongTable) = -1 := by
  rw [finiteWeight_fromInteractions]
  decide

end TokenLibTest.SetPositionalSeam
