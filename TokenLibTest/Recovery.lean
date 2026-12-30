-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Recovery

namespace TokenLibTest.Recovery
open TokenLib

theorem unreachable :
    ∃ d : Bool → Int, ∀ _x : Unit, ∀ r : Bool, False → 1 ≤ d r ∧ d r ≤ 0 := by
  exact (ReportDecoder.interval_iff (fun _ : Unit => fun _ : Bool => False)
    (fun _ => 1) (fun _ => 0)).mpr (fun _ _ _ h => h.elim)

theorem inverted :
    ¬ ∃ d : Unit → Int, ∀ r : Unit, 1 ≤ d r ∧ d r ≤ 0 := by
  rintro ⟨d,h⟩
  have := h ()
  omega

theorem odd :
    (∃ d : Unit → Int, ∀ b : Bool, (if b then (1:Int) else 0) - 1 ≤ d () ∧
      d () ≤ (if b then (1:Int) else 0) + 1) ∧
    ¬ ∃ d : Unit → Int, ∀ b : Bool, d () = (if b then (1:Int) else 0) := by
  refine ⟨⟨fun _ => 0, by decide⟩, ?_⟩
  rintro ⟨d,h⟩
  have : (0:Int) = 1 := (h false).symm.trans (h true)
  contradiction

def score (xs : List Bool) : Int := (xs.count true : Int)

/-- Each single replacement costs at most one, but a length-three
collision defeats any proposed decoder with uniform error one. -/
theorem local_not_global :
    (∀ (x y : Bool) (pre post : List Bool),
      score (pre ++ y :: post) - score (pre ++ x :: post) ≤ 1) ∧
    ¬ ∃ v : List Unit → Int, ∀ xs, score xs - 1 ≤ Transport.pull (fun _ => ()) v xs ∧
      Transport.pull (fun _ => ()) v xs ≤ score xs + 1 := by
  constructor
  · intro x y pre post
    cases x <;> cases y <;> simp [score] <;> omega
  · intro h
    have k := (Transport.approximate_iff (fun _ : Bool => ()) score 1 1).mp h
      [false,false,false] [true,true,true] rfl
    exact (by decide : ¬ score [true,true,true] - score [false,false,false] ≤ (1:Int)+1) k

theorem budget_cutoff :
    ∀ budget e : Nat, budget ≤ 2 → e = 0 →
      ¬ ∃ ks : List (List Nat), ks.length ≤ budget ∧ ∃ d : List Int → Int,
       ∀ w, Correlated.total w - e ≤ d (ks.map (Correlated.table w)) ∧
         d (ks.map (Correlated.table w)) ≤ Correlated.total w + e := by
  intro budget e hb he
  rw [Correlated.fixed_budget_iff]
  omega

end TokenLibTest.Recovery
