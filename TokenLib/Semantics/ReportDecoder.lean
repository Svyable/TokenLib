-- SPDX-License-Identifier: 0BSD
import Std

/-!
# Integer recovery from possibly ambiguous reports

An allowed report is a relation. A state can emit many reports or none.
On a nonempty fibre any one upper endpoint bounds all lower endpoints.
The largest lower endpoint is attained, even with infinitely many states.
This is an existence theorem, not an algorithm searching an infinite set.
-/

namespace TokenLib.ReportDecoder

universe u v
variable {W : Type u} {R : Type v}

/-- Distance from a bound is a descending natural number. -/
private theorem top {p : W → Prop} (lo : W → Int) (a : W) (ha : p a)
    (b : Int) (hb : ∀ x, p x → lo x ≤ b) :
    ∃ z, p z ∧ ∀ x, p x → lo x ≤ lo z := by
  suffices aux : ∀ n : Nat, ∀ y, p y → b - lo y ≤ n →
      ∃ z, p z ∧ ∀ x, p x → lo x ≤ lo z from
    aux (b - lo a).toNat a ha (by omega)
  intro n
  induction n with
  | zero =>
    intro y hy h
    exact ⟨y, hy, fun x hx => by have := hb x hx; omega⟩
  | succ n ih =>
    intro y hy h
    by_cases e : ∃ x, p x ∧ lo y < lo x
    · obtain ⟨x, hx, hxy⟩ := e
      exact ih x hx (by omega)
    · exact ⟨y, hy, fun x hx => by
        have h' : ¬lo y < lo x := fun hlt => e ⟨x, hx, hlt⟩
        omega⟩

/-- Use all ordered pairs, including diagonal pairs. The latter reject
inverted intervals at reachable states. Unused reports may return zero. -/
theorem interval_iff (allows : W → R → Prop) (lo hi : W → Int) :
    (∃ d : R → Int, ∀ x r, allows x r → lo x ≤ d r ∧ d r ≤ hi x) ↔
      ∀ r x y, allows x r → allows y r → lo x ≤ hi y := by
  constructor
  · rintro ⟨d, hd⟩ r x y hx hy
    exact Int.le_trans (hd x r hx).1 (hd y r hy).2
  · intro h
    suffices aux : ∀ r, ∃ z : Int, ∀ x, allows x r → lo x ≤ z ∧ z ≤ hi x by
      obtain ⟨d, hd⟩ := Classical.axiomOfChoice aux
      exact ⟨d, fun x r hx => hd r x hx⟩
    intro r
    by_cases e : ∃ x, allows x r
    · obtain ⟨a, ha⟩ := e
      obtain ⟨z, hz, best⟩ := top (p := fun x => allows x r) lo a ha (hi a)
        (fun x hx => h r x a hx ha)
      exact ⟨lo z, fun x hx => ⟨best x hx, h r z x hz hx⟩⟩
    · exact ⟨0, fun x hx => (e ⟨x, hx⟩).elim⟩

/-- Separate tolerances for underestimation and overestimation.
Only their sum controls feasibility for a fixed deterministic report. -/
theorem spread_iff (r : W → R) (u : W → Int) (under over : Nat) :
    (∃ d : R → Int, ∀ x, u x - under ≤ d (r x) ∧ d (r x) ≤ u x + over) ↔
      ∀ x y, r x = r y → u y - u x ≤ (under : Int) + over := by
  have h := interval_iff (fun x b => r x = b) (fun x => u x - under) (fun x => u x + over)
  constructor
  · rintro ⟨d, hd⟩ x y he
    have hp := h.mp ⟨d, fun z b hz => hz ▸ hd z⟩ (r y) y x rfl he
    omega
  · intro hp
    obtain ⟨d, hd⟩ := h.mpr (fun _ x y hx hy => by
      have := hp y x (hy.trans hx.symm)
      omega)
    exact ⟨d, fun x => hd x (r x) rfl⟩

/-- One attained directed gap certifies the least symmetric integer error. -/
theorem sharp_iff (r : W → R) (u : W → Int) (a b : W) (hab : r a = r b)
    (bound : ∀ x y, r x = r y → u y - u x ≤ u b - u a) (e : Nat) :
    (∃ d : R → Int, ∀ x, u x - e ≤ d (r x) ∧ d (r x) ≤ u x + e) ↔
      (u b - u a + 1) / 2 ≤ (e : Int) := by
  rw [spread_iff]
  constructor
  · intro h
    have := h a b hab
    omega
  · intro h x y he
    have := bound x y he
    omega

end TokenLib.ReportDecoder
