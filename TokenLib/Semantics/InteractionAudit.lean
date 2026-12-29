/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.SetPositionalSeam

/-!
# Null roles and interaction reconstruction audit

The positional Möbius transform is invertible in both directions without assuming
permutation invariance. Under order invariance, a role that can be added without changing
the valuation is exactly a role absent from every nonzero interaction coefficient.
These properties concern a supplied valuation, not empirical or causal independence.
-/

namespace TokenLib

/-- A role is null if inserting it at the front never changes the valuation. -/
def NullRole {α : Type} (x : α) (v : List α → Int) : Prop :=
  ∀ s, v (x :: s) = v s

private theorem directionalDifference_nullRole {α : Type} (x y : α)
    {v : List α → Int} (hv : OrderInvariant v) (hx : NullRole x v) :
    NullRole x (directionalDifference y v) := by
  intro s
  unfold directionalDifference
  rw [hv (List.Perm.swap x y s), hx (y :: s), hx s]

/-- A null role has zero interaction coefficient in every list containing it. -/
theorem finiteWeight_zero_of_nullRole {α : Type} (x : α) (xs : List α)
    (v : List α → Int) (hv : OrderInvariant v) (hnull : NullRole x v)
    (hx : x ∈ xs) : finiteWeight xs v = 0 := by
  induction xs generalizing v with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | he
    · subst y
      have hconst : (fun s => v (x :: s) - v s) = fun _ => 0 := by
        funext s
        rw [hnull s, Int.sub_self]
      simp only [finiteWeight, hconst]
      cases ys with
      | nil => rfl
      | cons z zs => exact finiteWeight_constant_nonempty z zs 0
    · exact ih (directionalDifference y v) (directionalDifference_orderInvariant y hv)
        (directionalDifference_nullRole x y hv hnull) he

private theorem positionalSum_zero {α : Type} (xs : List α) (f : List α → Int)
    (h : ∀ s, f s = 0) : positionalSum xs f = 0 := by
  induction xs generalizing f with
  | nil => simpa [positionalSum, positionalSubsets] using h []
  | cons x xs ih =>
    rw [positionalSum_cons, ih f h, ih _ (fun s => h (x :: s))]
    rfl

/-- Conversely, if every interaction containing a role vanishes, adding the role
has no effect. This direction needs no order-invariance hypothesis. -/
theorem nullRole_of_finiteWeight_zero {α : Type} (x : α) (v : List α → Int)
    (h : ∀ xs, x ∈ xs → finiteWeight xs v = 0) : NullRole x v := by
  intro s
  calc
    v (x :: s) = positionalSum (x :: s) (fun t => finiteWeight t v) :=
      (reconstruct_positional (x :: s) v).symm
    _ = positionalSum s (fun t => finiteWeight t v) +
        positionalSum s (fun t => finiteWeight (x :: t) v) := positionalSum_cons _ _ _
    _ = v s := by
      rw [positionalSum_zero s _ (fun t => h (x :: t) List.mem_cons_self), Int.add_zero]
      exact reconstruct_positional s v

theorem nullRole_iff_zero_interactions {α : Type} (x : α) (v : List α → Int)
    (hv : OrderInvariant v) :
    NullRole x v ↔ ∀ xs, x ∈ xs → finiteWeight xs v = 0 :=
  ⟨fun h xs hx => finiteWeight_zero_of_nullRole x xs v hv h hx,
    nullRole_of_finiteWeight_zero x v⟩

/-- The supplied coefficient table generates its positional valuation by summation
over all subsets of occurrences. -/
def valuationFromInteractions {α : Type} (w : List α → Int) : List α → Int :=
  fun xs => positionalSum xs w

/-- The directional difference of a reconstructed valuation shifts its coefficient table. -/
theorem directionalDifference_fromInteractions {α : Type} (x : α)
    (w : List α → Int) :
    directionalDifference x (valuationFromInteractions w) =
      valuationFromInteractions (fun s => w (x :: s)) := by
  funext s
  unfold directionalDifference valuationFromInteractions
  rw [positionalSum_cons]
  omega

/-- Reverse reconstruction: extracting interactions from any reconstructed
coefficient table returns the exact original table, not merely its total. -/
theorem finiteWeight_fromInteractions {α : Type} (xs : List α) (w : List α → Int) :
    finiteWeight xs (valuationFromInteractions w) = w xs := by
  induction xs generalizing w with
  | nil => simp [finiteWeight, valuationFromInteractions, positionalSum, positionalSubsets]
  | cons x xs ih =>
    rw [finiteWeight_cons_difference, directionalDifference_fromInteractions, ih]

/-- Complete reconstruction audit: a table reconstructs the valuation at every
list if and only if it agrees with the native extracted interaction at every list. -/
theorem reconstruction_audit_iff {α : Type} (v w : List α → Int) :
    (∀ xs, valuationFromInteractions w xs = v xs) ↔
      ∀ xs, w xs = finiteWeight xs v := by
  constructor
  · intro h xs
    rw [← finiteWeight_fromInteractions xs w, funext h]
  · intro h xs
    have he : w = fun s => finiteWeight s v := funext h
    rw [he]
    exact reconstruct_positional xs v

end TokenLib
