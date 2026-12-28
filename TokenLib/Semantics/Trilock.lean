/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import Std
import Lean.Elab.Tactic.Omega

/-!
# Typed semantic token TRILOCK

TokenLib's proposed vocabulary distinguishes semantic meaning from tokenizer IDs.
A token states an explicit predicate in a declared context and may carry an
executable checker with a soundness/completeness theorem.

TRILOCK names target complementarity of three distinct objects: their full
coalition reaches a supplied target, but every proper coalition fails.
The values in this first model are supplied integer quantities in common units.
No claim is made about how those values are measured, or that the proposed
word or underlying mathematics is novel.

The separate Möbius weights are classical finite inclusion–exclusion
coefficients. A target-lock predicate is not the sign of a Möbius coefficient.
-/

namespace TokenLib

/-- An operational semantic token binds a human-readable key to a typed meaning and
an executable checker with an exact specification. -/
structure SemanticToken (Context : Type) where
  key : String
  meaning : Context → Prop
  check : Context → Bool
  correct : ∀ x, check x = true ↔ meaning x

/-- The eight coalitions of three distinct roles. -/
inductive TripleCoalition where
  | empty | a | b | c | ab | ac | bc | abc
  deriving DecidableEq, Repr

/-- Role presence flags, used for the ordinary inclusion relation. -/
def TripleCoalition.flags : TripleCoalition → Bool × Bool × Bool
  | .empty => (false,false,false)
  | .a => (true,false,false)
  | .b => (false,true,false)
  | .c => (false,false,true)
  | .ab => (true,true,false)
  | .ac => (true,false,true)
  | .bc => (false,true,true)
  | .abc => (true,true,true)

/-- Every role in the smaller coalition occurs in the larger one. -/
def Subcoalition (x y : TripleCoalition) : Prop :=
  (x.flags.1 = true → y.flags.1 = true) ∧
  (x.flags.2.1 = true → y.flags.2.1 = true) ∧
  (x.flags.2.2 = true → y.flags.2.2 = true)

instance (x y : TripleCoalition) : Decidable (Subcoalition x y) := by
  unfold Subcoalition
  infer_instance

/-- A valuation in common integer units, not an inferred probability or utility. -/
abbrev TripleValuation := TripleCoalition → Int

/-- Optional semantic assumption: acquiring more objects never lowers the modeled value. -/
def MonotoneValuation (v : TripleValuation) : Prop :=
  ∀ x y, Subcoalition x y → v x ≤ v y

/-- Explicit construction from the eight coalition values. -/
def valuation (empty a b c ab ac bc abc : Int) : TripleValuation
  | .empty => empty
  | .a => a
  | .b => b
  | .c => c
  | .ab => ab
  | .ac => ac
  | .bc => bc
  | .abc => abc

/-- The seven strict failures and the one reaching condition defining the target lock. -/
def Trilock (v : TripleValuation) (target : Int) : Prop :=
  target ≤ v .abc ∧
    v .empty < target ∧ v .a < target ∧ v .b < target ∧ v .c < target ∧
      v .ab < target ∧ v .ac < target ∧ v .bc < target

instance (v : TripleValuation) (target : Int) : Decidable (Trilock v target) := by
  unfold Trilock
  infer_instance

/-- The finite checklist is equivalent to quantifying over every proper coalition. -/
theorem trilock_iff_every_proper (v : TripleValuation) (target : Int) :
    Trilock v target ↔ target ≤ v .abc ∧
      ∀ s : TripleCoalition, s ≠ .abc → v s < target := by
  constructor
  · rintro ⟨hf, he, ha, hb, hc, hab, hac, hbc⟩
    refine ⟨hf, ?_⟩
    intro s hs
    cases s with
    | empty => exact he
    | a => exact ha
    | b => exact hb
    | c => exact hc
    | ab => exact hab
    | ac => exact hac
    | bc => exact hbc
    | abc => exact False.elim (hs rfl)
  · rintro ⟨hf, h⟩
    exact ⟨hf, h .empty (by decide), h .a (by decide), h .b (by decide), h .c (by decide),
      h .ab (by decide), h .ac (by decide), h .bc (by decide)⟩

/-- The executable predicate checks the exact complete list, including the empty coalition. -/
def checkTrilock (v : TripleValuation) (target : Int) : Bool :=
  decide (Trilock v target)

/-- The checker is sound and complete for the specified meaning. -/
theorem checkTrilock_iff (v : TripleValuation) (target : Int) :
    checkTrilock v target = true ↔ Trilock v target := by
  simp [checkTrilock]

/-- Context for the first semantic word: three distinct objects and a valuation
assigned to their role coalitions. Distinctness rules out counting repetitions
of one object as a three-object lock. -/
structure TripleContext (Object : Type) where
  first : Object
  second : Object
  third : Object
  distinct : first ≠ second ∧ first ≠ third ∧ second ≠ third
  value : TripleValuation
  target : Int

/-- Proposed semantic word TRILOCK, not a model-tokenizer ID. -/
def trilockToken (Object : Type) : SemanticToken (TripleContext Object) :=
  { key := "TRILOCK"
    meaning := fun ctx => Trilock ctx.value ctx.target
    check := fun ctx => checkTrilock ctx.value ctx.target
    correct := fun ctx => checkTrilock_iff ctx.value ctx.target }

/-- Positive or negative interaction of objects is a signed coefficient,
defined relative to the chosen baseline. -/
def singletonWeight (empty a : Int) : Int := a - empty

/-- Classical pair Möbius coefficient. -/
def pairWeight (empty a b ab : Int) : Int := ab - a - b + empty

/-- Classical triple Möbius coefficient after all lower-order effects. -/
def tripleWeight (v : TripleValuation) : Int :=
  v .abc - v .ab - v .ac - v .bc + v .a + v .b + v .c - v .empty

/-- Exactly reconstruct the pair value from baseline, singleton and pair interaction. -/
theorem reconstruct_pair (empty a b ab : Int) :
    ab = empty + singletonWeight empty a + singletonWeight empty b +
      pairWeight empty a b ab := by
  unfold singletonWeight pairWeight
  omega

/-- Exactly reconstruct the three-object value from all interaction orders. -/
theorem reconstruct_triple (v : TripleValuation) :
    v .abc =
      v .empty + singletonWeight (v .empty) (v .a) +
      singletonWeight (v .empty) (v .b) + singletonWeight (v .empty) (v .c) +
      pairWeight (v .empty) (v .a) (v .b) (v .ab) +
      pairWeight (v .empty) (v .a) (v .c) (v .ac) +
      pairWeight (v .empty) (v .b) (v .c) (v .bc) + tripleWeight v := by
  unfold singletonWeight pairWeight tripleWeight
  omega

/-- Agreement on every proper coalition leaves the exact difference in full
coalition value equal to the difference of third-order coefficients. -/
theorem triple_difference_of_proper_agreement (u v : TripleValuation)
    (h : ∀ s : TripleCoalition, s ≠ .abc → u s = v s) :
    tripleWeight u - tripleWeight v = u .abc - v .abc := by
  unfold tripleWeight
  rw [h .empty (by decide), h .a (by decide), h .b (by decide), h .c (by decide),
    h .ab (by decide), h .ac (by decide), h .bc (by decide)]
  omega

/-- When every proper coalition has one common baseline, target lock is precisely
that baseline below target and the baseline plus pure triple interaction reaching it. -/
theorem trilock_iff_flat_proper (v : TripleValuation) (target baseline : Int)
    (h : ∀ s : TripleCoalition, s ≠ .abc → v s = baseline) :
    Trilock v target ↔ baseline < target ∧ target ≤ baseline + tripleWeight v := by
  have hfull : v .abc = baseline + tripleWeight v := by
    unfold tripleWeight
    rw [h .empty (by decide), h .a (by decide), h .b (by decide), h .c (by decide),
      h .ab (by decide), h .ac (by decide), h .bc (by decide)]
    omega
  rw [trilock_iff_every_proper, hfull]
  constructor
  · rintro ⟨hf, hp⟩
    have he := hp .empty (by decide)
    rw [h .empty (by decide)] at he
    exact ⟨he, hf⟩
  · rintro ⟨hb, hf⟩
    refine ⟨hf, fun s hs => ?_⟩
    rw [h s hs]
    exact hb

/-- Positional finite inclusion–exclusion weight by recursive signed difference.
When the input list is duplicate-free and the valuation ignores order, this is
the weight of the represented finite set. No global set-order invariance theorem
is asserted for arbitrary list-valued inputs. -/
def finiteWeight {α : Type} : List α → (List α → Int) → Int
  | [], value => value []
  | x :: xs, value => finiteWeight xs (fun s => value (x :: s) - value s)

/-- The empty weight retains the baseline. -/
theorem finiteWeight_empty {α : Type} (v : List α → Int) :
    finiteWeight [] v = v [] := rfl

/-- The first-order finite weight is the singleton increment. -/
theorem finiteWeight_single {α : Type} (x : α) (v : List α → Int) :
    finiteWeight [x] v = singletonWeight (v []) (v [x]) := rfl

/-- The second-order finite weight recovers the two-object Möbius coefficient. -/
theorem finiteWeight_pair {α : Type} (x y : α) (v : List α → Int) :
    finiteWeight [x,y] v = pairWeight (v []) (v [x]) (v [y]) (v [x,y]) := by
  simp only [finiteWeight, pairWeight]
  omega

/-- The third-order finite weight recovers the eight-term inclusion–exclusion coefficient. -/
theorem finiteWeight_triple {α : Type} (x y z : α) (v : List α → Int) :
    finiteWeight [x,y,z] v = v [x,y,z] - v [x,y] - v [x,z] - v [y,z] +
      v [x] + v [y] + v [z] - v [] := by
  simp only [finiteWeight]
  omega

/-- A constant valuation has zero weight for every nonempty finite family. -/
theorem finiteWeight_constant_nonempty {α : Type} (x : α) (xs : List α) (baseline : Int) :
    finiteWeight (x :: xs) (fun _ => baseline) = 0 := by
  have hz : ∀ ys : List α, finiteWeight ys (fun _ => 0) = 0 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [finiteWeight] using ih
  simpa [finiteWeight] using hz xs

/-- Arbitrary finite weights respect pointwise addition of supplied valuations. -/
theorem finiteWeight_add {α : Type} (xs : List α) (u v : List α → Int) :
    finiteWeight xs (fun s => u s + v s) = finiteWeight xs u + finiteWeight xs v := by
  induction xs generalizing u v with
  | nil => rfl
  | cons x xs ih =>
    simp only [finiteWeight]
    have hfun : (fun s => (u (x :: s) + v (x :: s)) - (u s + v s)) =
        (fun s => (u (x :: s) - u s) + (v (x :: s) - v s)) := by
      funext s
      omega
    rw [hfun]
    exact ih (fun s => u (x :: s) - u s) (fun s => v (x :: s) - v s)

end TokenLib
