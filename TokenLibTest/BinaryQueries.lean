-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.BinaryQueries

namespace TokenLibTest.BinaryQueries

open TokenLib TokenLib.Acquisition TokenLib.BinaryQueries

/-- Different hidden heights take genuinely different branches. -/
theorem branches :
    traceKeys (stair 0) (search 3 0) = [[3], [1], [0]] ∧
    traceKeys (stair 5) (search 3 0) = [[3], [5], [4]] ∧
    traceKeys (stair 7) (search 3 0) = [[3], [5], [6]] ∧
    answers (stair 5) (search 3 0) (indices 7) = 5 := by decide

theorem adjacent_gap :
    [[0], [1], [2], [3], [5], [6]].map (stair 4) =
      [[0], [1], [2], [3], [5], [6]].map (stair 5) ∧
    positionalSum (indices 7) (stair 4) ≠ positionalSum (indices 7) (stair 5) := by
  rw [total_stair 7 4 (by decide), total_stair 7 5 (by decide)]
  decide

/-- 1,048,576 possible exact answers. No need to enumerate those tables. -/
theorem million_heights (m : Nat) (hm : m ≤ 1048575) :
    (traceKeys (stair m) (search 20 0)).length = 20 ∧
      answers (stair m) (search 20 0) (indices 1048575) =
        positionalSum (indices 1048575) (stair m) :=
  (sharp 20).1 m hm

theorem million_fixed (ks : List (List Nat)) (decode : List Int → Int)
    (h : ∀ m, m ≤ 1048575 →
      decode (ks.map (stair m)) = positionalSum (indices 1048575) (stair m)) :
    1048575 ≤ ks.length :=
  fixed_lower 1048575 ks decode h

end TokenLibTest.BinaryQueries
