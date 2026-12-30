-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.NotationCodec

namespace TokenLibTest.NotationCodec

open TokenLib.NotationCodec

theorem latex_scripts :
    encodeString "\\alpha_{i}^{2}" =
      [.controlWord 'a' ['l','p','h','a'], .subMarker, .openBrace, .scalar 'i',
       .closeBrace, .superMarker, .openBrace, .scalar '2', .closeBrace] := by
  decide

theorem Unicode_scripts :
    encodeString "xᵢ²" = [.scalar 'x', .script 'ᵢ' 'i' .sub, .script '²' '2' .super] ∧
      encodeString "x_2" ≠ encodeString "x₂" := by
  decide

theorem command_boundaries :
    encodeString "\\alphaX" = [.controlWord 'a' ['l','p','h','a','X']] ∧
      encodeString "\\alpha X" =
        [.controlWord 'a' ['l','p','h','a'], .scalar ' ', .scalar 'X'] ∧
      encodeString "\\αa" = [.controlSymbol 'α', .scalar 'a'] := by
  decide

theorem literal_escape :
    encodeString "\\\\alpha" =
      [.controlSymbol '\\', .scalar 'a', .scalar 'l', .scalar 'p', .scalar 'h', .scalar 'a'] ∧
      encodeString "\\{x\\}\\_\\^" =
      [.controlSymbol '{', .scalar 'x', .controlSymbol '}', .controlSymbol '_', .controlSymbol '^'] := by
  decide

theorem malformed_preserved :
    encodeString "{_\\" = [.openBrace, .subMarker, .danglingEscape] ∧
      encodeString "}" = [.closeBrace] ∧
      encodeString "\\" = [.danglingEscape] := by
  decide

theorem combining_distinct :
    encodeString "é" = [.scalar 'e', .scalar '́'] ∧
      encodeString "é" = [.scalar 'é'] ∧ encodeString "é" ≠ encodeString "é" := by
  decide

theorem emoji_scalars :
    encodeString "👩‍🔬" = [.scalar '👩', .scalar '‍', .scalar '🔬'] ∧
      byteOffset (encodeString "👩‍🔬") 3 = 11 := by
  decide

theorem whitespace_and_nul :
    encode ['\r','\n', Char.ofNat 0, ' '] =
      [.scalar '\r', .scalar '\n', .scalar (Char.ofNat 0), .scalar ' '] := by
  decide

theorem spelling_ledger :
    (List.range 10).map (offset (encodeString "\\alpha_{i}^{2}")) =
      [0,6,7,8,9,10,11,12,13,14] ∧
    (List.range 4).map (byteOffset (encodeString "xᵢ²")) = [0,1,4,6] := by
  decide

theorem geek_hint_not_identity :
    notationHint 'ℕ' = some ("\\mathbb{N}", "\\nat") ∧
      encodeString "ℕ" ≠ encodeString "\\mathbb{N}" ∧
      encodeString "α" ≠ encodeString "\\alpha" := by
  decide

/-- One exact fragment from the canonical equation anatomy registry. -/
theorem geek_equation_fragment :
    encodeString "\\mathfrak u_{514}" =
      [.controlWord 'm' ['a','t','h','f','r','a','k'], .scalar ' ', .scalar 'u',
       .subMarker, .openBrace, .scalar '5', .scalar '1', .scalar '4', .closeBrace] := by
  decide

end TokenLibTest.NotationCodec
