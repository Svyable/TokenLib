/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.InteractionAudit

/-!
# Sparse reconstruction and sharp uncertainty certificates

A table is indexed by ordered sublists. Every occurrence contributes, including
equal sublists produced by different choices of positions. Bounds on a coefficient
apply to that one key wherever it occurs. Only local bounds are required.
-/

namespace TokenLib.Sparse

variable {α : Type}

abbrev Table (α : Type) := List α → Int

theorem sum_add (xs : List α) (f g : Table α) :
    positionalSum xs (fun s => f s + g s) = positionalSum xs f + positionalSum xs g := by
  induction xs generalizing f g with
  | nil => simp [positionalSum, positionalSubsets]
  | cons x xs ih =>
    rw [positionalSum_cons, positionalSum_cons x xs f, positionalSum_cons x xs g,
      ih f g, ih (fun s => f (x :: s)) (fun s => g (x :: s))]
    omega

theorem sum_neg (xs : List α) (f : Table α) :
    positionalSum xs (fun s => -f s) = -positionalSum xs f := by
  induction xs generalizing f with
  | nil => simp [positionalSum, positionalSubsets]
  | cons x xs ih =>
    rw [positionalSum_cons, positionalSum_cons x xs f, ih f, ih (fun s => f (x :: s))]
    omega

theorem sum_mono (xs : List α) (f g : Table α)
    (h : ∀ s, s.Sublist xs → f s ≤ g s) :
    positionalSum xs f ≤ positionalSum xs g := by
  induction xs generalizing f g with
  | nil => simpa [positionalSum, positionalSubsets] using h [] .slnil
  | cons x xs ih =>
    rw [positionalSum_cons, positionalSum_cons]
    exact Int.add_le_add (ih f g (fun s hs => h s (.cons x hs)))
      (ih (fun s => f (x :: s)) (fun s => g (x :: s))
        (fun s hs => h (x :: s) (.cons_cons x hs)))

def retain (keep : List α → Bool) (w : Table α) : Table α :=
  fun s => if keep s then w s else 0

def omitted (keep : List α → Bool) (w : Table α) : Table α :=
  fun s => if keep s then 0 else w s

theorem split_table (keep : List α → Bool) (w : Table α) :
    (fun s => retain keep w s + omitted keep w s) = w := by
  funext s
  cases h : keep s <;> simp [retain, omitted, h]

/-- An error ledger with signs. A zero total can hide offsetting omissions. -/
theorem exact_error (xs : List α) (keep : List α → Bool) (v : Table α) :
    v xs - positionalSum xs (retain keep (fun s => finiteWeight s v)) =
      positionalSum xs (omitted keep (fun s => finiteWeight s v)) := by
  have h := sum_add xs (retain keep (fun s => finiteWeight s v))
    (omitted keep (fun s => finiteWeight s v))
  rw [split_table] at h
  have hr : positionalSum xs (fun s => finiteWeight s v) = v xs := reconstruct_positional xs v
  omega

/-- Local coefficient uncertainty, allowing asymmetric bounds and fixed entries. -/
def Compatible (xs : List α) (lo hi v : Table α) : Prop :=
  ∀ s, s.Sublist xs → lo s ≤ finiteWeight s v ∧ finiteWeight s v ≤ hi s

theorem enclosure {xs : List α} {lo hi v : Table α} (h : Compatible xs lo hi v) :
    positionalSum xs lo ≤ v xs ∧ v xs ≤ positionalSum xs hi := by
  have hr : positionalSum xs (fun s => finiteWeight s v) = v xs := reconstruct_positional xs v
  have hl := sum_mono xs lo (fun s => finiteWeight s v) (fun s hs => (h s hs).1)
  have hu := sum_mono xs (fun s => finiteWeight s v) hi (fun s hs => (h s hs).2)
  omega

/-- Both endpoint tables are realized by genuine valuations. Equal sublists can
prevent intermediate integers from being realized. -/
theorem extremes {xs : List α} {lo hi : Table α}
    (h : ∀ s, s.Sublist xs → lo s ≤ hi s) :
    Compatible xs lo hi (valuationFromInteractions lo) ∧
      Compatible xs lo hi (valuationFromInteractions hi) := by
  constructor
  · intro s hs
    rw [finiteWeight_fromInteractions]
    exact ⟨Int.le_refl _, h s hs⟩
  · intro s hs
    rw [finiteWeight_fromInteractions]
    exact ⟨h s hs, Int.le_refl _⟩

theorem guarantee_iff {xs : List α} {lo hi : Table α}
    (h : ∀ s, s.Sublist xs → lo s ≤ hi s) (estimate tol : Int) :
    (∀ v, Compatible xs lo hi v →
      estimate - tol ≤ v xs ∧ v xs ≤ estimate + tol) ↔
    estimate - tol ≤ positionalSum xs lo ∧ positionalSum xs hi ≤ estimate + tol := by
  constructor
  · intro hall
    exact ⟨(hall _ (extremes h).1).1, (hall _ (extremes h).2).2⟩
  · rintro ⟨hl, hu⟩ v hv
    obtain ⟨ha, hb⟩ := enclosure hv
    omega

/-- The lower integer midpoint attains the smallest uniform integer tolerance. -/
theorem minimax {xs : List α} {lo hi : Table α}
    (h : ∀ s, s.Sublist xs → lo s ≤ hi s) (tol : Int) :
    (∃ estimate : Int, ∀ v, Compatible xs lo hi v →
      estimate - tol ≤ v xs ∧ v xs ≤ estimate + tol) ↔
    (positionalSum xs hi - positionalSum xs lo + 1) / 2 ≤ tol := by
  constructor
  · rintro ⟨estimate, he⟩
    have := (guarantee_iff h estimate tol).mp he
    omega
  · intro ht
    refine ⟨(positionalSum xs hi + positionalSum xs lo) / 2, ?_⟩
    apply (guarantee_iff h _ _).mpr
    omega

theorem guaranteed_iff {xs : List α} {lo hi : Table α}
    (h : ∀ s, s.Sublist xs → lo s ≤ hi s) (target : Int) :
    (∀ v, Compatible xs lo hi v → target ≤ v xs) ↔ target ≤ positionalSum xs lo := by
  constructor
  · exact fun hall => hall _ (extremes h).1
  · exact fun ht _ hv => Int.le_trans ht (enclosure hv).1

theorem possible_iff {xs : List α} {lo hi : Table α}
    (h : ∀ s, s.Sublist xs → lo s ≤ hi s) (target : Int) :
    (∃ v, Compatible xs lo hi v ∧ target ≤ v xs) ↔ target ≤ positionalSum xs hi := by
  constructor
  · rintro ⟨v, hv, ht⟩
    exact Int.le_trans ht (enclosure hv).2
  · exact fun ht => ⟨_, (extremes h).2, ht⟩

/-- Observed entries are exact. Only unobserved entries require a radius. -/
theorem sparse_bound (xs : List α) (keep : List α → Bool) (v r : Table α)
    (h : ∀ s, s.Sublist xs → keep s = false →
      -r s ≤ finiteWeight s v ∧ finiteWeight s v ≤ r s) :
    -positionalSum xs (omitted keep r) ≤
      v xs - positionalSum xs (retain keep (fun s => finiteWeight s v)) ∧
    v xs - positionalSum xs (retain keep (fun s => finiteWeight s v)) ≤
      positionalSum xs (omitted keep r) := by
  rw [exact_error, ← sum_neg]
  constructor
  · apply sum_mono
    intro s hs
    cases hk : keep s with
    | true => simp [omitted, hk]
    | false => simpa [omitted, hk] using (h s hs hk).1
  · apply sum_mono
    intro s hs
    cases hk : keep s with
    | true => simp [omitted, hk]
    | false => simpa [omitted, hk] using (h s hs hk).2

end TokenLib.Sparse
