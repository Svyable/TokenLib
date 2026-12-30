-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ReportDecoder
import TokenLib.Semantics.Transport
import TokenLib.Semantics.Correlated

/-! # Two clients of the same report criterion -/

namespace TokenLib.Transport

/-- Approximate recovery is a property of complete word collisions. -/
theorem approximate_iff {α β : Type} (f : α → β) (u : List α → Int)
    (under over : Nat) :
    (∃ v : List β → Int, ∀ xs, u xs - under ≤ pull f v xs ∧ pull f v xs ≤ u xs + over) ↔
    ∀ xs ys, xs.map f = ys.map f → u ys - u xs ≤ (under : Int) + over :=
  ReportDecoder.spread_iff (fun xs => xs.map f) u under over

/-- At zero tolerance the existing two-sided context test suffices. -/
theorem zero_iff_contexts {α β : Type} (f : α → β) (u : List α → Int) :
    (∃ v : List β → Int, ∀ xs, u xs ≤ pull f v xs ∧ pull f v xs ≤ u xs) ↔
      ∀ x y, f x = f y → ∀ pre post : List α,
        u (pre ++ x :: post) = u (pre ++ y :: post) := by
  rw [← lossless_iff_contexts, lossless_iff_decoder]
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v, fun xs => Int.le_antisymm (h xs).1 (h xs).2⟩
  · rintro ⟨v, h⟩
    exact ⟨v, fun xs => by simp [pull, h xs]⟩

end TokenLib.Transport

namespace TokenLib.Correlated

/-- The exact error frontier for a fixed query budget on the four correlated
tables. Repeated, silent and off-domain keys are allowed. -/
theorem fixed_budget_iff (budget e : Nat) :
    (∃ ks : List (List Nat), ks.length ≤ budget ∧ ∃ d : List Int → Int,
      ∀ w, total w - e ≤ d (ks.map (table w)) ∧ d (ks.map (table w)) ≤ total w + e) ↔
      2 ≤ e ∨ (1 ≤ budget ∧ 1 ≤ e) ∨ 3 ≤ budget := by
  constructor
  · rintro ⟨ks, hlen, d, hd⟩
    by_cases he : e = 0
    · subst e
      exact Or.inr (Or.inr (Nat.le_trans (fixed_lower_bound ks d (fun w => by
        have := hd w
        omega)) hlen))
    cases ks with
    | cons k ks =>
      rw [List.length_cons] at hlen
      omega
    | nil =>
      have h0 : 0 - (e : Int) ≤ d [] ∧ d [] ≤ 0 + e := hd (false, false)
      have h3 : 3 - (e : Int) ≤ d [] ∧ d [] ≤ 3 + e := hd (true, true)
      omega
  · rintro (h | ⟨hb, he⟩ | h)
    · refine ⟨[], Nat.zero_le _, ?_⟩
      apply (ReportDecoder.spread_iff _ _ e e).mpr
      rintro ⟨a,b⟩ ⟨c,d⟩ _
      have : (3 : Int) ≤ (e : Int) + e := by omega
      apply Int.le_trans _ this
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    · refine ⟨[first], hb, ?_⟩
      apply (ReportDecoder.spread_iff _ _ e e).mpr
      rintro ⟨a,b⟩ ⟨c,d⟩
      have cap : (2 : Int) ≤ (e : Int) + e := by omega
      suffices same : [first].map (table (a,b)) = [first].map (table (c,d)) →
          total (c,d) - total (a,b) ≤ 2 from fun hs => Int.le_trans (same hs) cap
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    · refine ⟨[[0], [1], [0, 1]], h, List.sum, fun w => ?_⟩
      rw [fixed_three_exact]
      omega

end TokenLib.Correlated
