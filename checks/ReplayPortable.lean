-- SPDX-License-Identifier: 0BSD
import Lean.Data.Json
import TokenLib.Semantics.Portable

/-!
Replay browser exports as data only. The parser and file I/O are outside the
typed theorems. Pass an independent UTF-8 source as a second argument in text mode.
-/

open Lean (Json)
open TokenLib

private def atom (j : Json) : Except String GlyphWire.Atom := do
  let #[kind, value] ← j.getArr? | throw "Expected [kind, value]"
  let n ← value.getNat?
  match ← kind.getNat? with
  | 0 =>
    unless n.isValidChar do throw "Invalid Unicode scalar"
    return .inl (Char.ofNat n)
  | 1 =>
    if h : n < 137468 then return .inr ⟨n, h⟩
    throw "Invalid private slot"
  | _ => throw "Unknown atom kind"

private def replay (j : Json) (original : Option ByteArray) : Except String Nat := do
  unless (← j.getObj?).size == 4 && (← j.getObjValAs? String "format") == "TokenLib.Portable.1" do
    throw "Bad format or field count"
  let input ← (← j.getObjVal? "atoms").getArr?
  let ascii ← j.getObjValAs? String "ascii"
  if input.size > 4096 || ascii.utf8ByteSize > 49152 then throw "Export too large"
  let atoms := (← input.mapM atom).toList
  match ← j.getObjValAs? String "mode" with
  | "text" =>
    let xs ← atoms.mapM fun a => match a with
      | .inl c => pure c
      | .inr _ => throw "Slot in plain text"
    unless AsciiSpelling.encode xs == ascii.toList && AsciiSpelling.decode ascii.toList == some xs do
      throw "Noncanonical spelling or text mismatch"
    if let some bytes := original then
      unless (String.ofList xs).toUTF8 == bytes do throw "Original UTF-8 differs"
  | "tagged" =>
    if original.isSome then throw "A plain file cannot witness private roles"
    unless Portable.pack atoms == ascii.toList && Portable.unpack ascii.toList == some atoms do
      throw "Noncanonical spelling or tagged message mismatch"
  | _ => throw "Unknown mode"
  return input.size

def main (args : List String) : IO Unit := do
  match args with
  | ["--test-batch", path] =>
    let cases ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)).bind Json.getArr?
    if cases.isEmpty then throw (IO.userError "Empty fixture")
    for item in cases do
      let #[expected, cert] ← IO.ofExcept item.getArr? | throw (IO.userError "Bad case")
      let ok ← IO.ofExcept expected.getBool?
      match replay cert none with
      | .ok _ => unless ok do throw (IO.userError "Unexpected acceptance")
      | .error e => if ok then throw (IO.userError e)
    IO.println s!"Portable replay cases passed: {cases.size}"
  | [path] | [path, _] =>
    let file ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
    let original ← (args.drop 1).head?.mapM fun name => IO.FS.readBinFile name
    let n ← IO.ofExcept <| replay file original
    IO.println s!"Portable spelling verified for {n} atoms."
  | _ => throw (IO.userError "Expected a JSON certificate and optional UTF-8 source")
