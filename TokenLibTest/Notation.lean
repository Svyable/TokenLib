-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.NotationBridge

/-! # Positive and adversarial source-level tests -/

namespace TokenLibTest.Notation
open TokenLib.Notation

theorem control_boundary :
    check .latex "\\alphaβ".toList
      [⟨.controlWord, "\\alpha".toList⟩, ⟨.scalar, ['β']⟩] = true ∧
    check .text "\\alphaβ".toList
      [⟨.controlWord, "\\alpha".toList⟩, ⟨.scalar, ['β']⟩] = false := by
  decide +kernel

theorem escaped :
    check .latex "\\_\\{%}\r\n\\".toList
      [⟨.controlSymbol, ['\\','_']⟩, ⟨.controlSymbol, ['\\','{']⟩,
       ⟨.comment, ['%','}']⟩, ⟨.space, ['\r']⟩, ⟨.space, ['\n']⟩, ⟨.danglingEscape, ['\\']⟩] =
      true := by
  decide +kernel

/-- This segmentation even reconstructs the exact bytes. -/
theorem false_split :
    let ts : List Token := [⟨.controlWord, "\\alph".toList⟩, ⟨.scalar, ['a']⟩]
    decode ts = "\\alpha".toList ∧ check .latex "\\alpha".toList ts = false := by
  decide +kernel

theorem scope :
    let s : Scope := ⟨[.sup], .sub⟩
    let a : Token := ⟨.scalar, ['1']⟩
    context s a = .sub ∧ context (advance s a) a = .sup ∧
    advance s ⟨.comment, ['%', '}']⟩ = s ∧ advance s ⟨.space, [' ']⟩ = s ∧
    context s ⟨.supGlyph, ['²']⟩ = .sup := by
  decide +kernel

theorem forged_scope :
    let first : Row := ⟨⟨.supMark, ['^']⟩, 0, 1, 0, 1, 0, .plain⟩
    let next : Row := ⟨⟨.scalar, ['2']⟩, 1, 2, 1, 2, 0, .sup⟩
    verify .latex ['^', '2'] [first, next] = true ∧
    verify .latex ['^', '2'] [first, {next with script := .sub}] = false := by
  decide +kernel

theorem unicode_offsets :
    let row : Row := ⟨⟨.supGlyph, ['²']⟩, 0, 1, 0, 2, 0, .sup⟩
    verify .text ['²'] [row] = true ∧
    verify .text ['²'] [{row with byteEnd := 1}] = false ∧
    scalarKind '₂' = .subGlyph ∧ scalarKind '™' = .supGlyph ∧
    scalarKind (Char.ofNat 0x200d) = .invisible ∧ scalarKind (Char.ofNat 0x301) = .combining := by
  decide +kernel

theorem distinct_spellings (m : Mode) :
    tokenize m "x²".toList ≠ tokenize m "x^2".toList ∧
    tokenize m "x^2".toList ≠ tokenize m "x^{2}".toList ∧
    tokenize m "é".toList ≠ tokenize m ['e', Char.ofNat 0x301] := by
  simp only [ne_eq, same_tokens_iff]
  decide +kernel

theorem id_controls :
    let v : Book := [['\\','a']]
    pieceIds v ⟨.controlWord, ['\\','a']⟩ = [0x110000] ∧
    pieceIds v ⟨.controlWord, ['\\','b']⟩ = [92, 98] ∧
    readId v 0x110001 = none ∧ readId v 0xd800 = none ∧
    decodeIds v [0x110000, 0x2082] = some ['\\','a','₂'] := by
  decide +kernel

theorem spelling_is_not_canonical :
    let v : Book := [['\\','a']]
    let rs : List Row := [⟨⟨.controlWord, ['\\','a']⟩, 0, 2, 0, 2, 0, .plain⟩]
    decodeIds v [92, 97] = some ['\\','a'] ∧
    verifyIds v .latex ['\\','a'] rs [92, 97] = false ∧
    verifyIds v .latex ['\\','a'] rs [0x110000] = true := by
  decide +kernel

/-- The scalar ID for ² is 178. The byte layer instead starts from C2 B2,
merges those bytes into its own ID 256 and rejects an altered scalar ID. -/
private def squareVocab : TokenLib.RankedMerge.Vocabulary
  | 256 => [0xc2, 0xb2]
  | i => [UInt8.ofNat i]

set_option maxRecDepth 4096 in
theorem squareMerge :
    let rs : List Row := [⟨⟨.supGlyph, ['²']⟩, 0, 1, 0, 2, 0, .sup⟩]
    let rules : List TokenLib.RankedMerge.Rule := [⟨0xc2, 0xb2, 256⟩]
    mergeChecked [] .text "²" rs [178] squareVocab rules = some [256] ∧
    mergeChecked [] .text "²" rs [50] squareVocab rules = none := by
  decide +kernel

end TokenLibTest.Notation
