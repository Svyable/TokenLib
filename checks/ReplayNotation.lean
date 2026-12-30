-- SPDX-License-Identifier: 0BSD
import Lean.Data.Json
import TokenLib.Semantics.NotationIds

/-! Replay JSON as data. Never elaborate source supplied by a certificate.
For one export, use: lake env lean --run checks/ReplayNotation.lean file.json
Pass the original UTF-8 file as the second argument for an external source check.
The JSON reader and file IO are outside the typed verification theorem.
-/

open Lean (Json)
open TokenLib.Notation

private def readKind : String → Except String Kind
  | "controlWord" => pure .controlWord
  | "controlSymbol" => pure .controlSymbol
  | "comment" => pure .comment
  | "danglingEscape" => pure .danglingEscape
  | "openGroup" => pure .openGroup
  | "closeGroup" => pure .closeGroup
  | "subMark" => pure .subMark
  | "supMark" => pure .supMark
  | "mathShift" => pure .mathShift
  | "align" => pure .align
  | "parameter" => pure .parameter
  | "tie" => pure .tie
  | "space" => pure .space
  | "invisible" => pure .invisible
  | "combining" => pure .combining
  | "subGlyph" => pure .subGlyph
  | "supGlyph" => pure .supGlyph
  | "scalar" => pure .scalar
  | _ => throw "Unknown token kind"

private def readRow (j : Json) : Except String Row := do
  let #[k, text, i, e, b, f, d, role] ← j.getArr? | throw "Expected eight fields per row"
  let script : Script ← match ← role.getStr? with
    | "" => pure .plain
    | "sub" => pure .sub
    | "sup" => pure .sup
    | _ => throw "Unknown script"
  return ⟨⟨← readKind (← k.getStr?), (← text.getStr?).toList⟩,
    ← i.getNat?, ← e.getNat?, ← b.getNat?, ← f.getNat?, ← d.getNat?, script⟩

private def replay (j : Json) (original : Option ByteArray) : Except String Nat := do
  unless (← j.getObj?).size == 5 && (← j.getObjValAs? String "schema") == "TokenLib.Notation.1" do
    throw "Unknown schema or unexpected fields"
  let mode : Mode ← match ← j.getObjValAs? String "mode" with
    | "latex" => pure .latex
    | "text" => pure .text
    | _ => throw "Unknown mode"
  let source ← j.getObjValAs? String "source"
  if let some bytes := original then
    unless bytes == source.toUTF8 do throw "Original UTF-8 bytes differ"
  let data ← (← j.getObjVal? "tokens").getArr?
  let rows ← data.mapM readRow
  let ids ← j.getObjValAs? (List Nat) "ids"
  unless verifyIds book mode source.toList rows.toList ids do
    throw "Wrong spelling, segmentation, token kind, offsets, depth, script or ID stream"
  return rows.size

def main (args : List String) : IO Unit := do
  match args with
  | ["--test-batch", path] =>
    -- Regression fixtures pair a Boolean expectation with each JS export.
    let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
    let cases ← IO.ofExcept data.getArr?
    let mut index := 0
    for item in cases do
      let #[expected, cert] ← IO.ofExcept item.getArr? | throw <| IO.userError "Bad test case"
      let accept ← IO.ofExcept expected.getBool?
      match replay cert none with
      | .ok _ => if !accept then throw <| IO.userError s!"Unexpected acceptance at {index}"
      | .error e => if accept then throw <| IO.userError s!"Case {index} failed: {e}"
      index := index + 1
    IO.println s!"Notation replay cases passed: {index}"
  | [path] | [path, _] =>
    let original ← (args.drop 1).head?.mapM fun name => IO.FS.readBinFile name
    let cert ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
    let n ← IO.ofExcept <| replay cert original
    IO.println s!"Accepted {n} tokens against {if original.isSome then "original bytes" else "embedded source"}"
  | _ => throw <| IO.userError "Usage: ReplayNotation.lean certificate.json [original.txt]"
