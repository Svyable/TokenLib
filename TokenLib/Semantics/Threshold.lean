-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Trilock

/-!
# Integer targets under independent coalition errors

Two endpoint checks decide whether a lock survives every valuation in a
closed integer box. The lower endpoint uses the thresholded interaction
certificate. The upper endpoint uses the original TRILOCK checklist.
-/

namespace TokenLib.Threshold

/-- Transport a checker along an explicit map of typed contexts. -/
def pull {α β : Type} (f : β → α) (p : SemanticToken α) : SemanticToken β where
  key := p.key
  meaning x := p.meaning (f x)
  check x := p.check (f x)
  correct x := p.correct (f x)

/-- Conjunction requires one common context. Keys are display labels. -/
def both {α : Type} (p q : SemanticToken α) : SemanticToken α where
  key := "(" ++ p.key ++ " ∧ " ++ q.key ++ ")"
  meaning x := p.meaning x ∧ q.meaning x
  check x := p.check x && q.check x
  correct x := by simp only [Bool.and_eq_true, p.correct x, q.correct x]

theorem both_iff {α : Type} (p q : SemanticToken α) (x : α) :
    (both p q).check x = true ↔ p.meaning x ∧ q.meaning x :=
  (both p q).correct x

/-- Integer maximum, expressed as a comparison for the executable checklist. -/
def peak (a b : Int) : Int := if a ≤ b then b else a

theorem peak_lt (a b t : Int) : peak a b < t ↔ a < t ∧ b < t := by
  unfold peak
  split <;> omega

/-- Includes the empty coalition even for nonmonotone valuations. -/
def properPeak (v : TripleValuation) : Int :=
  peak (v .empty) (peak (v .a) (peak (v .b) (peak (v .c)
    (peak (v .ab) (peak (v .ac) (v .bc))))))

theorem lock_iff (v : TripleValuation) (t : Int) :
    Trilock v t ↔ properPeak v < t ∧ t ≤ v .abc := by
  simp only [Trilock, properPeak, peak_lt]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Apply the target comparison before taking interaction coefficients. -/
def indicator (v : TripleValuation) (t : Int) : TripleValuation :=
  fun s => if t ≤ v s then 1 else 0

theorem indicator_lock_iff (v : TripleValuation) (t : Int) :
    Trilock (indicator v t) 1 ↔ Trilock v t := by
  have reach (s : TripleCoalition) : 1 ≤ indicator v t s ↔ t ≤ v s := by
    unfold indicator
    split <;> omega
  have miss (s : TripleCoalition) : indicator v t s < 1 ↔ v s < t := by
    unfold indicator
    split <;> omega
  simp only [Trilock, reach, miss]

/-- A unit indicator coefficient certifies a lock exactly when all proper
coalitions miss. Without the latter check the coefficient can mislead. -/
theorem indicator_certificate (v : TripleValuation) (t : Int) :
    Trilock v t ↔ properPeak v < t ∧ tripleWeight (indicator v t) = 1 := by
  have key (h : properPeak v < t) :
      Trilock v t ↔ tripleWeight (indicator v t) = 1 := by
    have flat : ∀ s : TripleCoalition, s ≠ .abc → indicator v t s = 0 := by
      intro s hs
      have hbad : v s < t := by
        simp only [properPeak, peak_lt] at h
        cases s <;> first | contradiction | omega
      exact ite_eq_right (show ¬ t ≤ v s by omega)
    have cap : ¬ Trilock (indicator v t) 2 := by
      intro hlock
      have hf := hlock.1
      unfold indicator at hf
      split at hf <;> omega
    rw [trilock_iff_flat_proper _ _ 0 flat] at cap
    rw [← indicator_lock_iff, trilock_iff_flat_proper _ _ 0 flat]
    omega
  constructor
  · intro h
    have hp := ((lock_iff v t).mp h).1
    exact ⟨hp, (key hp).mp h⟩
  · exact fun h => (key h.1).mpr h.2

/-- A second executable implementation of the typed target predicate. -/
def indicatorToken (α : Type) : SemanticToken (TripleContext α) where
  key := "TRILOCK via threshold indicator"
  meaning x := Trilock x.value x.target
  check x := decide (properPeak x.value < x.target ∧
    tripleWeight (indicator x.value x.target) = 1)
  correct x := by
    rw [decide_eq_true_eq]
    exact (indicator_certificate x.value x.target).symm

/-- A single fixed target must work for every admissible valuation.
Each of the eight coordinates may vary independently by up to r units. -/
def Robust (v : TripleValuation) (t : Int) (r : Nat) : Prop :=
  ∀ w : TripleValuation, (∀ s, v s - (r : Int) ≤ w s ∧ w s ≤ v s + (r : Int)) →
    Trilock w t

/-- The strict lower endpoint comes from proper coalitions. The inclusive
upper endpoint comes from the full coalition. Both bounds are necessary. -/
theorem robust_iff (v : TripleValuation) (t : Int) (r : Nat) :
    Robust v t r ↔ properPeak v + (r : Int) < t ∧ t ≤ v .abc - (r : Int) := by
  constructor
  · intro h
    have up := h (fun s => v s + (r : Int)) (by intro s; omega)
    have down := h (fun s => v s - (r : Int)) (by intro s; omega)
    have strict : properPeak v < t - (r : Int) := by
      simp only [Trilock] at up
      simp only [properPeak, peak_lt]
      omega
    exact ⟨by omega, down.1⟩
  · intro h w hw
    rw [trilock_iff_every_proper]
    constructor
    · have hb := hw .abc
      omega
    · intro s hs
      have low : Trilock v (t - (r : Int)) := (lock_iff v _).mpr (by omega)
      have below := ((trilock_iff_every_proper v _).mp low).2 s hs
      have hb := hw s
      omega

/-- Explicit target transport leaves the three distinct roles unchanged. -/
def shift {α : Type} (d : Int) (x : TripleContext α) : TripleContext α :=
  { x with target := x.target + d }

/-- No enumeration of perturbed valuations is needed. -/
def robustToken (α : Type) (r : Nat) : SemanticToken (TripleContext α) :=
  both (pull (shift (-(r : Int))) (indicatorToken α))
    (pull (shift (r : Int)) (trilockToken α))

theorem robustToken_iff {α : Type} (x : TripleContext α) (r : Nat) :
    (robustToken α r).check x = true ↔ Robust x.value x.target r := by
  rw [(robustToken α r).correct]
  change (Trilock x.value (x.target + -(r : Int)) ∧
    Trilock x.value (x.target + (r : Int))) ↔ Robust x.value x.target r
  rw [lock_iff, lock_iff, robust_iff]
  omega

theorem robust_exists_iff (v : TripleValuation) (r : Nat) :
    (∃ t, Robust v t r) ↔ properPeak v + 2 * (r : Int) < v .abc := by
  constructor
  · rintro ⟨t, h⟩
    rw [robust_iff] at h
    omega
  · intro h
    exact ⟨v .abc - (r : Int), (robust_iff _ _ _).mpr (by omega)⟩

def bestRadius (v : TripleValuation) : Nat :=
  ((v .abc - properPeak v - 1) / 2).toNat

def center (v : TripleValuation) : Int := (v .abc + properPeak v + 1) / 2

/-- A nonempty nominal target interval admits an explicit optimal choice.
The subtracted unit accounts for strict failure at the lower boundary. -/
theorem sharp_radius (v : TripleValuation) (h : properPeak v < v .abc) :
    Robust v (center v) (bestRadius v) ∧
      ∀ (r : Nat) (t : Int), Robust v t r → r ≤ bestRadius v := by
  constructor
  · rw [robust_iff]
    unfold center bestRadius
    omega
  · intro r t ht
    rw [robust_iff] at ht
    unfold bestRadius
    omega

end TokenLib.Threshold
