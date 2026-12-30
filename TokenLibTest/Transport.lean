/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.Transport

namespace TokenLibTest.Transport

open TokenLib TokenLib.Transport

/-- A coalition earns one unit exactly when it covers the required symbols. -/
def coverage {α : Type} [DecidableEq α] (a b c : α) : TripleValuation :=
  let score := fun ys => if sameSupportCheck ys [a, b, c] then (1 : Int) else 0
  valuation (score []) (score [a]) (score [b]) (score [c])
    (score [a,b]) (score [a,c]) (score [b,c]) (score [a,b,c])

def client : TripleContext Nat :=
  ⟨0, 1, 2, by decide, coverage 0 1 2, 1⟩

theorem distinct_client :
    (trilockToken Nat).check (relabel Nat.succ (fun _ _ h => Nat.succ.inj h) client) =
      true := by decide

/-- Identifying the first two symbols makes the first/third pair sufficient. -/
theorem collision_loses_minimality :
    (trilockToken Nat).check client = true ∧
    coverage false false true .ac = 1 ∧
    checkTrilock (coverage false false true) 1 = false := by decide

def hit (xs : List Unit) : Int := if xs = [] then 0 else 1

/-- Positional losslessness does not force transport of support coefficients. -/
theorem collision_changes_support :
    supportWeight [false,true] (pull (fun _ : Bool => ()) hit) = -1 ∧
    supportWeight [(),()] hit = 1 := by decide

def wantsBoth (xs : List Bool) : Int := if true ∈ xs ∧ false ∈ xs then 1 else 0

/-- Agreement on singletons misses the first relevant two-symbol context. -/
theorem singletons_insufficient :
    wantsBoth [false] = wantsBoth [true] ∧
    ¬ Lossless (fun _ : Bool => ()) (fun xs => finiteWeight xs wantsBoth) := by
  refine ⟨by decide, ?_⟩
  intro h
  have hv := (lossless_iff_interactions (fun _ : Bool => ()) wantsBoth).mpr h
  exact (by decide : wantsBoth [false,true] ≠ wantsBoth [false,false])
    (hv [false,true] [false,false] rfl)

end TokenLibTest.Transport
