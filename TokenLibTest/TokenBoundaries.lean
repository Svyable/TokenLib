-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.TokenBoundaries

/-!
# Whole-token truncation fixtures

Recorded with npm tiktoken 1.0.22, encode("A👩‍🔬!", [], []), no normalization.
The tables pair token IDs with their decoded bytes in order. The grapheme
partition is supplied separately. Lean checks the consequences of these inputs.
It does not derive the vocabulary, the encoding, or the segmentation.
-/

namespace TokenLibTest.TokenBoundaries

open TokenLib.TokenBoundaries

def graphemes : Pieces :=
  [[0x41], [0xf0, 0x9f, 0x91, 0xa9, 0xe2, 0x80, 0x8d, 0xf0, 0x9f, 0x94, 0xac], [0x21]]

def o200k : List (Nat × List UInt8) :=
  [(32, [0x41]), (28823, [0xf0, 0x9f, 0x91]), (102, [0xa9]),
   (2524, [0xe2, 0x80, 0x8d]), (51843, [0xf0, 0x9f, 0x94]), (105, [0xac]), (0, [0x21])]

def cl100k : List (Nat × List UInt8) :=
  [(32, [0x41]), (9468, [0xf0, 0x9f]), (239, [0x91]), (102, [0xa9]),
   (378, [0xe2, 0x80]), (235, [0x8d]), (9468, [0xf0, 0x9f]), (242, [0x94]),
   (105, [0xac]), (0, [0x21])]

def oStream (b : Nat) : Stream := ⟨o200k.map Prod.snd, b⟩
def clStream (b : Nat) : Stream := ⟨cl100k.map Prod.snd, b⟩

theorem byte_cuts :
    cuts graphemes = [0, 1, 12, 13] ∧
    cuts (o200k.map Prod.snd) = [0, 1, 4, 5, 8, 11, 12, 13] ∧
    cuts (cl100k.map Prod.snd) = [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13] := by
  decide

/-- Five o200k_base tokens stop inside the microscope scalar.
Three stop after the woman scalar but inside the supplied grapheme. -/
theorem two_kinds_of_split :
    offset (o200k.map Prod.snd) 5 = 11 ∧ checkedBest graphemes [oStream 5] = some 1 ∧
    offset (o200k.map Prod.snd) 3 = 5 ∧ checkedBest graphemes [oStream 3] = some 1 := by
  decide

theorem joint_budget_jump :
    checkedBest graphemes [oStream 6, clStream 8] = some 1 ∧
    checkedBest graphemes [oStream 6, clStream 9] = some 12 ∧
    checkedBest graphemes [oStream 7, clStream 10] = some 13 := by
  decide

theorem joint_optimum :
    Witness graphemes [oStream 6, clStream 9] 12 ∧
    ∀ k, Witness graphemes [oStream 6, clStream 9] k → k ≤ 12 :=
  (checkedBest_iff _ _ _).mp joint_budget_jump.2.1

/-- o200k_base encodes "a" as [64] and "ab" as [378].
Re-encoding the one-byte prefix can realize a cut absent from the cached stream. -/
theorem reencoding_changes_cuts :
    1 ∈ reachable ⟨[[0x61]], 1⟩ ∧ 1 ∉ reachable ⟨[[0x61, 0x62]], 1⟩ := by
  decide

/-- Synthetic encodings of "abcde". Taking the smaller of the separate
maxima would return two, which splits the other encoder's first token. -/
theorem intersect_before_maximizing :
    let g : Pieces := [[97], [98], [99], [100], [101]]
    let e : Stream := ⟨[[97, 98], [99, 100, 101]], 1⟩
    let f : Stream := ⟨[[97, 98, 99], [100, 101]], 1⟩
    checkedBest g [e] = some 2 ∧ checkedBest g [f] = some 3 ∧
    checkedBest g [e, f] = some 0 := by
  decide

/-- Even agreement on every offset cannot make different bytes a valid source. -/
theorem source_mismatch :
    checkedBest [[97]] [⟨[[98]], 1⟩] = none ∧
    checkedBest [[97]] [⟨[[97]], 0⟩] = some 0 := by
  decide

end TokenLibTest.TokenBoundaries
