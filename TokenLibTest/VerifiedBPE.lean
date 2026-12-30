-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.VerifiedBPE

/-! # Canonical byte-merge traces and counterexamples -/

namespace TokenLibTest.VerifiedBPE

open TokenLib.VerifiedBPE

/-- In this small dictionary "bc" beats the earlier "ab". Then "bcd" is
available. The IDs for singletons do not have to equal their byte values. -/
private def sample : Vocabulary where
  rank
    | [97] => some 11
    | [98] => some 12
    | [99] => some 13
    | [100] => some 14
    | [98, 99] => some 20
    | [97, 98] => some 21
    | [98, 99, 100] => some 22
    | [97, 97] => some 23
    | _ => none
  bytes
    | 11 => some [97]
    | 12 => some [98]
    | 13 => some [99]
    | 14 => some [100]
    | 20 => some [98, 99]
    | 21 => some [97, 98]
    | 22 => some [98, 99, 100]
    | 23 => some [97, 97]
    | _ => none

theorem lowest_rank :
    verify sample [97, 98, 99, 100] [⟨1, 20⟩, ⟨1, 22⟩] [11, 22] = true ∧
    verify sample [97, 98, 99, 100] [⟨0, 21⟩] [21, 13, 14] = false ∧
    decode sample [21, 13, 14] = some [97, 98, 99, 100] := by
  decide +kernel

theorem leftmost :
    verify sample [97, 97, 97] [⟨0, 23⟩] [23, 11] = true ∧
    verify sample [97, 97, 97] [⟨1, 23⟩] [11, 23] = false ∧
    decode sample [11, 23] = some [97, 97, 97] := by
  decide +kernel

theorem must_finish :
    verify sample [97, 98, 99, 100] [⟨1, 20⟩] [11, 20, 14] = false ∧
    verify sample [97, 98, 99, 100] [⟨1, 20⟩, ⟨1, 22⟩, ⟨0, 23⟩] [11, 22] = false ∧
    verify sample [97, 98, 99, 100] [⟨1, 21⟩, ⟨1, 22⟩] [11, 22] = false := by
  decide +kernel

theorem shortcut :
    verify sample [98, 99, 100] [] [22] = true ∧
    verify sample [98, 99, 100] [⟨0, 20⟩, ⟨0, 22⟩] [22] = false ∧
    verify sample [] [] [] = true ∧ encode sample [255] = none := by
  decide +kernel

/-- A corrupt intermediate entry is rejected even if the final ID list
decodes successfully and contains none of the corrupt IDs. -/
private def damaged : Vocabulary :=
  { sample with bytes := fun id => if id = 20 then some [66] else sample.bytes id }

theorem missing_inverse :
    decode damaged [11, 22] = some [97, 98, 99, 100] ∧
    encode damaged [97, 98, 99, 100] = none := by
  decide +kernel

/-- Separate compact fixtures for ₁, UTF-8 E2 82 81. The ordinary IDs come
from the pinned tiktoken 1.0.22 tables. These are deliberately restricted
vocabularies containing only the pieces used in this example. -/
private def subOne (cl : Bool) : Vocabulary where
  rank
    | [226] => some 158
    | [130] => some 224
    | [129] => some 223
    | [226, 130] => some (if cl then 16275 else 38207)
    | [226, 130, 129] => if cl then some 32086 else none
    | _ => none
  bytes
    | 158 => some [226]
    | 224 => some [130]
    | 223 => some [129]
    | 16275 => if cl then some [226, 130] else none
    | 38207 => if cl then none else some [226, 130]
    | 32086 => if cl then some [226, 130, 129] else none
    | _ => none

theorem subscript_one :
    verify (subOne true) [226, 130, 129] [] [32086] = true ∧
    verify (subOne false) [226, 130, 129] [⟨0, 38207⟩] [38207, 223] = true ∧
    verify (subOne false) [226, 130, 129] [] [32086] = false := by
  decide +kernel

/-- The same bytes can have different valid traces if the caller changes
the segment boundaries. The checker rejects fabricated, missing or empty parts. -/
theorem supplied_boundaries :
    let whole : SegmentTrace := ⟨[98, 99, 100], [], [22]⟩
    let left : SegmentTrace := ⟨[98], [], [12]⟩
    let right : SegmentTrace := ⟨[99, 100], [], [13, 14]⟩
    verifySegments sample [98, 99, 100] [whole] = true ∧
    verifySegments sample [98, 99, 100] [left, right] = true ∧
    verifySegments sample [98, 99, 100] [left] = false ∧
    verifySegments sample [98, 99, 100] [right, left] = false ∧
    verifySegments sample [98, 99, 100] [left, ⟨[], [], []⟩, right] = false ∧
    verifySegments sample [98, 99, 100] [⟨[98, 99, 100], [], [12, 13, 14]⟩] = false ∧
    verifySegments sample [] [] = true := by
  decide +kernel

/-- One malformed entry invalidates the ordinary table regardless of
whether the source under investigation uses the affected IDs. -/
theorem duplicated_entry (ranks : Std.HashMap Bytes Nat) :
    tableOK #[[1], [1]] ranks ≠ true := by
  intro h
  have hz := table_no_alias h (i := 0) (j := 1) (p := [1]) (by decide) (by decide)
  contradiction

end TokenLibTest.VerifiedBPE
