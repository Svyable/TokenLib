-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Correlated
import TokenLib.Semantics.Acquisition

namespace TokenLibTest.Correlated

open TokenLib.Correlated TokenLib.Acquisition

/-- Run the correlated example through the very same policy interface. -/
def routed : Policy Nat :=
  .ask first fun r => .ask (next r) fun a => .done (fun _ => response r a)

theorem two_questions (w : World) :
    (traceKeys (table w) routed).length = 2 ∧
      answers (table w) routed [0,1] = total w :=
  ⟨rfl, adaptive_exact w⟩

theorem route_is_real :
    traceKeys (table (true, true)) routed = [[0], [0,1]] ∧
    traceKeys (table (false, true)) routed = [[0], [1]] := by decide

/-- The four worlds exclude the table with both payloads high. -/
theorem no_rectangle (w : World) :
    ¬ (table w [1] = 2 ∧ table w [0,1] = 2) := by
  rcases w with ⟨r, a⟩
  cases r <;> cases a <;> decide

end TokenLibTest.Correlated
