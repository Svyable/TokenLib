-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Portable

namespace TokenLibTest.Portable

open TokenLib

example : AsciiSpelling.encode "π₂".toList = "\\u{3C0}\\u{2082}".toList := by decide +kernel
example : AsciiSpelling.encode "\\u{3C0}".toList = "\\\\u{3C0}".toList := by decide +kernel
example : AsciiSpelling.encode ['\x00', '\r', '\n', '\x7f'] =
    "\\u{0}\\u{D}\\u{A}\\u{7F}".toList := by decide +kernel
example : AsciiSpelling.decode "\\u{D800}".toList = none := by decide +kernel
example : AsciiSpelling.decode "\\u{110000}".toList = none := by decide +kernel
example : AsciiSpelling.decode "\\u{041}".toList = none := by decide +kernel
example : AsciiSpelling.decode "\\u{41}".toList = none := by decide +kernel
example : AsciiSpelling.decode "\\u{3c0}".toList = none := by decide +kernel
example : AsciiSpelling.encode "é".toList ≠ AsciiSpelling.encode ['e', Char.ofNat 769] := by
  rw [Ne, AsciiSpelling.encode_injective]
  decide +kernel

def slot : ScalarAtlas.Slot := ⟨82, by decide⟩

example : Portable.pack [.inr slot] = "\\u{E052}".toList := by decide +kernel
example : Portable.pack [.inl (Char.ofNat 0xE052)] = "\\\\\\u{E052}".toList := by decide +kernel
example : Portable.unpack "\\\\".toList = none := by decide +kernel
example : Portable.unpack "\\\\x".toList = none := by decide +kernel

def sample : List GlyphWire.Atom :=
  [.inr slot, .inl (ScalarAtlas.slotChar slot).val] ++
    "👩🏽‍🔬 क्षि é ܐ π₂".toList.map Sum.inl

example : Portable.unpack (Portable.pack sample) = some sample :=
  Portable.unpack_pack sample

end TokenLibTest.Portable
