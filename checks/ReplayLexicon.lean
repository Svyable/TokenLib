-- SPDX-License-Identifier: 0BSD
import Lean.Data.Json
import TokenLib.Semantics.VerifiedBPE
import TokenLib.Semantics.MathSpelling
import TokenLib.Semantics.VocabularyDesign

/-!
Replay Notation Lab exports as data, never as Lean source.
Run with `lake env lean --run checks/ReplayLexicon.lean packet.json tableDir`.
The caller supplies the reference ordinary rank tables. Their provenance,
JSON parsing and the choice of pretoken boundaries are outside the proofs.
-/

open Lean (Json)
open TokenLib
open TokenLib.VerifiedBPE (Bytes Move SegmentTrace Vocabulary tableOK fromTable verifySegments)

private def fields (j : Json) (n : Nat) : Except String Unit := do
  unless (← j.getObj?).size == n do throw "Unexpected field count"

private def boundedArray (j : Json) (key : String) (limit : Nat) : Except String (Array Json) := do
  let xs ← (← j.getObjVal? key).getArr?
  if xs.size > limit then throw s!"Too many entries in {key}"
  return xs

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def sourceOf (j : Json) : Except String String := do
  let s ← j.getObjValAs? String "source"
  if s.utf8ByteSize > 512 then throw "Source exceeds 512 UTF-8 bytes"
  return s

/-- Contiguous rank IDs, each stored as a one-byte length and that many raw bytes. -/
private def loadTable (dir : System.FilePath) (name : String) (size : Nat) : IO Vocabulary := do
  let data ← IO.FS.readBinFile (dir / (name ++ ".bin"))
  let mut rows : Array Bytes := Array.emptyWithCapacity size
  let mut ranks : Std.HashMap Bytes Nat := Std.HashMap.emptyWithCapacity size
  let mut offset := 0
  for id in [:size] do
    if offset >= data.size then throw <| IO.userError s!"Missing {name} rank {id}"
    let len := data[offset]!.toNat
    offset := offset + 1
    if len == 0 || offset + len > data.size then throw <| IO.userError s!"Bad {name} rank {id}"
    let row := (data.extract offset (offset + len)).data.toList
    rows := rows.push row
    ranks := ranks.insert row id
    offset := offset + len
  unless offset == data.size && tableOK rows ranks do
    throw <| IO.userError s!"Invalid ordinary rank table {name}"
  return fromTable rows ranks

private structure Tables where
  o200k : Vocabulary
  cl100k : Vocabulary

private def readMove (j : Json) : Except String Move := do
  let #[i, r] ← j.getArr? | throw "Expected [index, rank]"
  return ⟨← i.getNat?, ← r.getNat?⟩

private def readSegment (j : Json) : Except String SegmentTrace := do
  fields j 3
  let s ← j.getObjValAs? String "text"
  if s.isEmpty || s.utf8ByteSize > 512 then throw "Invalid segment length"
  let moves ← (← boundedArray j "moves" (s.utf8ByteSize - 1)).mapM readMove
  let ids ← (← boundedArray j "ids" s.utf8ByteSize).mapM Json.getNat?
  return ⟨bytes s, moves.toList, ids.toList⟩

private def replayBPE (packet : Json) (tables : Option Tables) : Except String Unit := do
  fields packet 3
  let source := bytes (← sourceOf packet)
  let some tables := tables | throw "Missing BPE tables"
  let models ← packet.getObjVal? "models"
  fields models 2
  for (name, vocab) in [("o200k_base", tables.o200k), ("cl100k_base", tables.cl100k)] do
    let mut remaining := source.length
    let mut segments := #[]
    for j in ← boundedArray models name source.length do
      let segment ← readSegment j
      if segment.input.length > remaining then throw "Segments exceed source length"
      remaining := remaining - segment.input.length
      segments := segments.push segment
    unless verifySegments vocab source segments.toList do
      throw s!"Wrong {name} partition, merge trace or token IDs"

/-- For at most 512 pieces, even 3^512 fits well inside this decimal limit. -/
private def decimal (j : Json) (key : String) : Except String Nat := do
  let raw ← j.getObjValAs? String key
  if raw.utf8ByteSize > 512 then throw s!"Oversized {key}"
  let some n := raw.toNat? | throw s!"Expected decimal {key}"
  unless raw == toString n do throw s!"Noncanonical decimal {key}"
  return n

private def replayMathRow (row : Json) : Except String (List String) := do
  fields row 4
  let source ← sourceOf row
  let heads := (← (← boundedArray row "heads" source.length).mapM Json.getStr?).toList
  let rank ← decimal row "rank"
  let capacity ← decimal row "capacity"
  unless MathCompression.checkPacket source heads rank capacity do
    throw "Wrong math spelling, rank or capacity"
  return heads

private def replayMath (packet : Json) : Except String Unit := do
  fields packet 3
  let #[a, b] ← (← packet.getObjVal? "rows").getArr? | throw "Expected two math rows"
  let same ← packet.getObjValAs? Bool "same"
  let left ← replayMathRow a
  let right ← replayMathRow b
  unless same == (left == right) do throw "Wrong comparison of spelling heads"

-- Sum of binomial coefficients through the slot budget (at most three).
private def subsets (n slots : Nat) : Nat :=
  1 + (if slots >= 1 then n else 0) +
      (if slots >= 2 then n * (n - 1) / 2 else 0) +
      (if slots >= 3 then n * (n - 1) * (n - 2) / 6 else 0)

private def replayInvent (packet : Json) : Except String Unit := do
  fields packet 5
  let slots ← (← packet.getObjVal? "slots").getNat?
  if slots > 3 then throw "Slot budget exceeds three"
  let count ← (← packet.getObjVal? "count").getNat?
  let dict ← (← boundedArray packet "dictionary" slots).mapM Json.getStr?
  let rows ← (← boundedArray packet "rows" 12).mapM Json.getStr?
  if (rows.map String.length).toList.sum > 64 then throw "Corpus exceeds 64 scalars"
  let corpus := rows.toList.map String.toList
  let n := (VocabularyDesign.pool corpus).length
  if n > 96 || subsets n slots > 4000 then throw "Search exceeds replay budget"
  let best := VocabularyDesign.invent corpus slots
  unless dict.toList == best.map (fun p => String.ofList (p.1 :: p.2)) &&
      count == VocabularyDesign.cost corpus best do
    throw "Wrong optimal dictionary or cost"

private def replay (tables : Option Tables) (packet : Json) : Except String Unit := do
  match ← packet.getObjValAs? String "schema" with
  | "TokenLib.BPE.1" => replayBPE packet tables
  | "TokenLib.Math.1" => replayMath packet
  | "TokenLib.Invent.1" => replayInvent packet
  | _ => throw "Unknown replay schema"

private def readCase (item : Json) : Except String (Bool × Json) := do
  fields item 2
  return (← item.getObjValAs? Bool "ok", ← item.getObjVal? "packet")

-- Lean.Json replaces unmatched surrogate escapes with U+FFFD. Reject them
-- before decoding so a damaged source cannot pass as a literal U+FFFD.
private def pairedEscapes (needLow : Bool) : List Char → Bool
  | [] => !needLow
  | '\\' :: 'u' :: d :: h :: _ :: _ :: rest =>
    let surrogate := d.toLower == 'd' && h.toLower >= '8'
    let low := surrogate && h.toLower >= 'c'
    (needLow == low) && pairedEscapes (surrogate && !low) rest
  | '\\' :: _ :: rest | _ :: rest => !needLow && pairedEscapes false rest

def main (args : List String) : IO Unit := do
  let (batch, path, dir) ← match args with
    | ["--test-batch", path, dir] => pure (true, path, dir)
    | [path, dir] => pure (false, path, dir)
    | _ => throw <| IO.userError "Usage: ReplayLexicon.lean [--test-batch] input.json tableDir"
  let some raw := String.fromUTF8? (← IO.FS.readBinFile path)
    | throw <| IO.userError "Expected valid UTF-8"
  if raw.contains "\\u" && !pairedEscapes false raw.toList then
    throw <| IO.userError "Unpaired Unicode surrogate escape"
  let data ← IO.ofExcept <| Json.parse raw
  let cases ← if batch then do
    IO.ofExcept <| (← IO.ofExcept data.getArr?).mapM readCase
  else pure #[(true, data)]
  let needsTables := cases.any fun (_, j) =>
    (j.getObjValAs? String "schema").toOption == some "TokenLib.BPE.1" && (sourceOf j).isOk
  let tables ← if needsTables then do
    pure <| some (Tables.mk (← loadTable dir "o200k_base" 199998) (← loadTable dir "cl100k_base" 100256))
  else pure none
  for ((accept, packet), i) in cases.zipIdx do
    match replay tables packet with
    | .ok _ => if !accept then throw <| IO.userError s!"Unexpected acceptance at {i}"
    | .error e => if accept then throw <| IO.userError s!"Case {i} failed: {e}"
  if batch then IO.println s!"Lexicon replay cases passed: {cases.size}"
  else IO.println s!"Accepted {← IO.ofExcept (data.getObjValAs? String "schema")}"
