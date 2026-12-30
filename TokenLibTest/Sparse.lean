/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.Sparse

namespace TokenLibTest.Sparse

open TokenLib TokenLib.Sparse

/-- A machine requires all three distinct parts. -/
def assembled (s : List Nat) : Int :=
  if 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s then 7 else 0

def lowOrder (s : List Nat) : Bool := decide (s.length ≤ 2)

theorem triple_blind_spot :
    positionalSum [1,2,3] (retain lowOrder (fun s => finiteWeight s assembled)) = 0 ∧
    positionalSum [1,2,3] (omitted lowOrder (fun s => finiteWeight s assembled)) = 7 ∧
    assembled [1,2,3] = 7 := by decide

def oneKey (s : List Nat) : Int := if s = [1] then 5 else 0

theorem repeated_key :
    positionalSum [1,1,1] oneKey = 15 ∧
      positionalSum [1,1,1] (omitted (fun s => decide (s = [1])) oneKey) = 0 := by decide

theorem repeated_key_minimax (tol : Int) :
    (∃ z : Int, ∀ v, Compatible [1,1,1] (fun _ => 0) oneKey v →
      z - tol ≤ v [1,1,1] ∧ v [1,1,1] ≤ z + tol) ↔ 8 ≤ tol := by
  have h : ∀ s : List Nat, s.Sublist [1,1,1] → 0 ≤ oneKey s := by
    intro s _
    unfold oneKey
    split <;> decide
  rw [minimax (lo := fun _ => 0) h]
  rfl

/-- Three copies of the same coefficient cannot generate a total of one. -/
theorem gap_inside_envelope (v : Table Nat)
    (hv : Compatible [1,1,1] (fun _ => 0) oneKey v) : v [1,1,1] ≠ 1 := by
  have ha := hv [] (by simp)
  have hb := hv [1,1] (.cons 1 (List.Sublist.refl _))
  have hc := hv [1,1,1] (List.Sublist.refl _)
  have h : positionalSum [1,1,1] (fun s => finiteWeight s v) = v [1,1,1] :=
    reconstruct_positional _ _
  simp [oneKey] at ha hb hc
  simp only [positionalSum_cons] at h
  have hz (w : Table Nat) : positionalSum [] w = w [] := by
    simp [positionalSum, positionalSubsets]
  simp only [hz] at h
  omega

end TokenLibTest.Sparse
