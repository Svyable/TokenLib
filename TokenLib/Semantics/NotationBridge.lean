-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.NotationIds
import TokenLib.Semantics.ScriptCodec
import TokenLib.Semantics.NotationCodec
import TokenLib.Semantics.RankedMerge

/-!
# Interoperability between TokenLib notation formats

The streaming codec treats percent literally. The source scanner can collect
comments. Convert by exact spelling, never by zipping token positions. The
ranked merge layer consumes the recovered UTF-8 bytes, never the numeric IDs
of the notation vocabulary. Each layer keeps its own ID space.
-/

namespace TokenLib.Notation

def fromStream (v : Book) (m : Mode) (ts : List NotationCodec.Token) : List Nat :=
  encodeIds v m (NotationCodec.decode ts)

def toStream (v : Book) (ids : List Nat) : Option (List NotationCodec.Token) :=
  (decodeIds v ids).map NotationCodec.encode

theorem stream_roundtrip_iff (v : Book) (m : Mode) (ts : List NotationCodec.Token) :
    toStream v (fromStream v m ts) = some ts ↔ NotationCodec.Canonical ts := by
  simp only [toStream, fromStream, ids_roundtrip, Option.map_some, Option.some.injEq,
    NotationCodec.Canonical]

theorem verified_stream (v : Book) (m : Mode) (xs : List Char) (rs : List Row) (ids : List Nat)
    (h : verifyIds v m xs rs ids = true) :
    toStream v ids = some (NotationCodec.encode xs) ∧
    fromStream v m (NotationCodec.encode xs) = ids := by
  rw [((verifyIds_iff _ _ _ _ _).mp h).2, toStream, ids_roundtrip, fromStream,
    NotationCodec.decode_encode]
  exact ⟨rfl, rfl⟩

def level : NotationCodec.ScriptSide → ScriptCodec.Level
  | .super => .sup
  | .sub => .sub

/-- Backward compatibility on the entire domain of the original script table. -/
theorem old_script_agrees (c : Char) (side : NotationCodec.ScriptSide) (base : Char)
    (h : NotationCodec.scriptInfo c = some (side, base)) :
    ScriptCodec.unpack c = some (level side, base) := by
  unfold NotationCodec.scriptInfo at h
  split at h <;> cases h <;> decide +kernel

/-- Check the lexical certificate *before* invoking the byte-merge layer. -/
def mergeChecked (v : Book) (m : Mode) (s : String) (rs : List Row) (ids : List Nat)
    (voc : RankedMerge.Vocabulary) (rules : List RankedMerge.Rule) : Option (List Nat) := do
  guard (verifyIds v m s.toList rs ids)
  let cs ← decodeIds v ids
  RankedMerge.checkedEncode voc rules (String.ofList cs).toUTF8.data.toList

theorem mergeChecked_sound (v : Book) (m : Mode) (s : String) (rs : List Row) (ids : List Nat)
    (voc : RankedMerge.Vocabulary) (rules : List RankedMerge.Rule) (out : List Nat)
    (h : mergeChecked v m s rs ids voc rules = some out) :
    ids = encodeIds v m s.toList ∧ RankedMerge.decode voc out = s.toUTF8.data.toList ∧
    RankedMerge.step rules out = none := by
  cases hv : verifyIds v m s.toList rs ids with
  | false => rw [mergeChecked, hv] at h; contradiction
  | true =>
    have hd := (verified_ids _ _ _ _ _ hv).1
    simp [mergeChecked, hv, hd] at h
    exact ⟨((verifyIds_iff _ _ _ _ _).mp hv).2, RankedMerge.checkedEncode_sound _ _ _ _ h⟩

end TokenLib.Notation
