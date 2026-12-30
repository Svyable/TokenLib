-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.AsciiSpelling
import TokenLib.Semantics.GlyphWire
import TokenLib.Semantics.NotationIds

/-!
# Portable symbol messages

A literal and a custom symbol may have the same printed glyph. The wire layer
carries their roles. The outer layer transports that stream in printable ASCII.
The format tag belongs to the envelope: plain Unicode text and a tagged message
are different types even if their ASCII payloads coincide.
-/

namespace TokenLib.Portable

open GlyphWire (Atom)
open ScalarAtlas (Slot slotChar)

def pack (xs : List Atom) : List Char :=
  AsciiSpelling.encode (GlyphWire.encode xs)

def unpack (s : List Char) : Option (List Atom) :=
  (AsciiSpelling.decode s).bind GlyphWire.decode

theorem printable (xs : List Atom) (c : Char) (hc : c ∈ pack xs) :
    AsciiSpelling.Printable c :=
  AsciiSpelling.encode_printable _ c hc

/-- Store or concatenate complete messages without a delimiter. -/
theorem pack_append (xs ys : List Atom) : pack (xs ++ ys) = pack xs ++ pack ys := by
  rw [pack, GlyphWire.encode_append, AsciiSpelling.encode_append]
  rfl

theorem unpack_pack (xs : List Atom) : unpack (pack xs) = some xs := by
  simp [unpack, pack, AsciiSpelling.decode_encode, GlyphWire.decode_encode]

theorem unpack_iff (s : List Char) (xs : List Atom) :
    unpack s = some xs ↔ s = pack xs := by
  constructor
  · unfold unpack
    cases h : AsciiSpelling.decode s with
    | none => intro he; contradiction
    | some mid =>
      intro he
      have hm := (GlyphWire.decode_iff mid xs).mp he
      rw [(AsciiSpelling.decode_iff _ _).mp h, hm]
      rfl
  · rintro rfl
    exact unpack_pack xs

theorem pack_injective : Function.Injective pack := by
  intro xs ys h
  simpa only [unpack_pack, Option.some.injEq] using congrArg unpack h

/-- One private-use code point, two roles. Equal rendering does not merge them. -/
theorem distinct_roles (s : Slot) :
    pack [.inl (slotChar s).val] ≠ pack [.inr s] := by
  intro h
  have he := pack_injective h
  cases he

/-- A format-blind reader cannot distinguish these two payloads. -/
theorem mode_matters (s : Slot) :
    AsciiSpelling.encode [(slotChar s).val] = pack [.inr s] := by
  rw [pack, GlyphWire.slot_singleton]

/-- The library's notation vocabulary also transports a tagged message intact,
for either lexer mode and even a supplied book containing duplicates. -/
theorem via_notation (v : Notation.Book) (m : Notation.Mode) (xs : List Atom) :
    (Notation.decodeIds v (Notation.encodeIds v m (pack xs))).bind unpack = some xs := by
  rw [Notation.ids_roundtrip]
  exact unpack_pack xs

end TokenLib.Portable
