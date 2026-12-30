-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ScalarAtlas

/-! # UTF-16 and private-use boundary controls -/

namespace TokenLibTest.ScalarAtlas

open TokenLib.ScalarAtlas

/-- The woman scientist grapheme spans three scalar reads and five UTF-16 units. -/
theorem scientist :
    units '👩' ++ units (Char.ofNat 0x200d) ++ units '🔬' =
      [0xd83d, 0xdc69, 0x200d, 0xd83d, 0xdd2c] ∧
    read [0xd83d, 0xdc69, 0x200d, 0xd83d, 0xdd2c] =
      some ('👩', [0x200d, 0xd83d, 0xdd2c]) ∧
    read [0xd83d, 0xdd2c, 0x21] = some ('🔬', [0x21]) := by
  decide

theorem malformed :
    read [] = none ∧ read [0xd800] = none ∧ read [0xdfff] = none ∧
    read [0xdc00, 0xd800] = none ∧ read [0xd800, 0xd800] = none ∧
    read [0xdbff, 0xe000] = none ∧ read [0x10000] = none := by
  decide

/-- A successful first read need not imply that the entire input is valid. -/
theorem tail_untouched :
    read [0x41, 0xd800] = some ('A', [0xd800]) ∧ read [0xd800] = none := by
  decide

theorem extreme_scalars :
    read [0] = some (Char.ofNat 0, []) ∧
    read [0xd800, 0xdc00] = some (Char.ofNat 0x10000, []) ∧
    read [0xdbff, 0xdfff] = some (Char.ofNat 0x10ffff, []) := by
  decide

theorem slot_endpoints :
    slotCode 0 = 0xe000 ∧ slotCode 6399 = 0xf8ff ∧
    slotCode 6400 = 0xf0000 ∧ slotCode 71933 = 0xffffd ∧
    slotCode 71934 = 0x100000 ∧ slotCode 137467 = 0x10fffd := by
  decide

theorem noncharacters_excluded :
    ¬ PrivateUse 0xffffe ∧ ¬ PrivateUse 0xfffff ∧
    ¬ PrivateUse 0x10fffe ∧ ¬ PrivateUse 0x10ffff := by
  decide

theorem slot_reader :
    readSlot [0xe000, 0x21] = some (0, [0x21]) ∧
    readSlot [0xdb80, 0xdc00] = some (6400, []) ∧
    readSlot [0xdbff, 0xdffd] = some (137467, []) ∧
    readSlot [0xdbff, 0xdfff] = none ∧
    readSlot [0xd83d, 0xdd2c] = none := by
  decide

end TokenLibTest.ScalarAtlas
