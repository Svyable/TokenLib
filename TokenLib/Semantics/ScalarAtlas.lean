-- SPDX-License-Identifier: 0BSD
import Std
import Lean.Elab.Tactic.Omega

/-!
# Strict UTF-16 scalar reads and private-use indexing

The input consists of natural numbers representing UTF-16 code units in logical
order. A read consumes one scalar, rejects malformed leading units and leaves
the remaining list untouched. No byte order, normalization, or replacement
policy is implicit. See the Unicode Standard, §3.9 (UTF-16) and §23.5
(private-use characters). Slot indices are zero-based in code point order.
Private use by itself assigns no meaning, glyph, or tokenizer ID.
-/

namespace TokenLib.ScalarAtlas

/-- A valid BMP scalar occupies one code unit. -/
abbrev Single (u : Nat) : Prop :=
  u < 0xd800 ∨ (0xe000 ≤ u ∧ u < 0x10000)

/-- A supplementary scalar requires a high surrogate followed by a low one. -/
abbrev Pair (u v : Nat) : Prop :=
  0xd800 ≤ u ∧ u < 0xdc00 ∧ 0xdc00 ≤ v ∧ v < 0xe000

def combine (u v : Nat) : Nat :=
  0x10000 + (u - 0xd800) * 1024 + (v - 0xdc00)

def units (c : Char) : List Nat :=
  if c.toNat < 0x10000 then [c.toNat]
  else [0xd800 + (c.toNat - 0x10000) / 1024, 0xdc00 + (c.toNat - 0x10000) % 1024]

def readPair (u : Nat) : List Nat → Option (Char × List Nat)
  | [] => none
  | v :: tail => if Pair u v then some (Char.ofNat (combine u v), tail) else none

def read : List Nat → Option (Char × List Nat)
  | [] => none
  | u :: tail => if Single u then some (Char.ofNat u, tail) else readPair u tail

theorem ofNat_exact {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  rfl

theorem units_single {u : Nat} (h : Single u) : units (Char.ofNat u) = [u] := by
  unfold Single at h
  have hv : u.isValidChar := by unfold Nat.isValidChar; omega
  rw [units, ofNat_exact hv, ite_eq_left (by omega)]

theorem units_pair {u v : Nat} (h : Pair u v) :
    units (Char.ofNat (combine u v)) = [u, v] := by
  unfold Pair at h
  have hv : (combine u v).isValidChar := by unfold combine Nat.isValidChar; omega
  rw [units, ofNat_exact hv, ite_eq_right (by unfold combine; omega)]
  have hi : 0xd800 + (combine u v - 0x10000) / 1024 = u := by unfold combine; omega
  have lo : 0xdc00 + (combine u v - 0x10000) % 1024 = v := by unfold combine; omega
  rw [hi, lo]

/-- Encoding a scalar in front of any future input preserves the future exactly. -/
theorem read_units_append (c : Char) (tail : List Nat) :
    read (units c ++ tail) = some (c, tail) := by
  have hv : c.toNat.isValidChar := c.valid
  unfold Nat.isValidChar at hv
  unfold units
  split
  · have hs : Single c.toNat := by unfold Single; omega
    change read (c.toNat :: tail) = _
    rw [read, ite_eq_left hs, Char.ofNat_toNat]
  · let u := 0xd800 + (c.toNat - 0x10000) / 1024
    let v := 0xdc00 + (c.toNat - 0x10000) % 1024
    have hp : Pair u v := by unfold Pair u v; omega
    have hs : ¬ Single u := by unfold Single; unfold Pair at hp; omega
    have he : combine u v = c.toNat := by unfold combine u v; omega
    change read (u :: v :: tail) = _
    rw [read, ite_eq_right hs, readPair, ite_eq_left hp, he, Char.ofNat_toNat]

/-- Success is equivalent to the exact canonical UTF-16 prefix and suffix. -/
theorem read_iff (xs : List Nat) (c : Char) (tail : List Nat) :
    read xs = some (c, tail) ↔ xs = units c ++ tail := by
  constructor
  · intro hr
    cases xs with
    | nil => contradiction
    | cons u rest =>
      rw [read] at hr
      split at hr
      · rename_i hs
        cases hr
        rw [units_single hs]
        rfl
      · cases rest with
        | nil => contradiction
        | cons v left =>
          rw [readPair] at hr
          split at hr
          · rename_i hp
            obtain ⟨hc, ht⟩ := Prod.mk.inj (Option.some.inj hr)
            rw [← hc, ← ht, units_pair hp]
            rfl
          · contradiction
  · rintro rfl
    exact read_units_append c tail

/-- Two different scalars cannot be prefixes of the same unit stream. -/
theorem unique_encoding (c d : Char) (xs ys : List Nat) :
    units c ++ xs = units d ++ ys ↔ c = d ∧ xs = ys := by
  constructor
  · intro h
    have he := read_units_append c xs
    rw [h, read_units_append] at he
    cases he
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The three Unicode private-use areas exclude the two plane-end noncharacters
of each supplementary plane. -/
abbrev PrivateUse (n : Nat) : Prop :=
  (0xe000 ≤ n ∧ n ≤ 0xf8ff) ∨
  (0xf0000 ≤ n ∧ n ≤ 0xffffd) ∨
  (0x100000 ≤ n ∧ n ≤ 0x10fffd)

abbrev Slot := Fin 137468
abbrev PrivateChar := { c : Char // PrivateUse c.toNat }

def slotCode (s : Slot) : Nat :=
  if s.val < 6400 then 0xe000 + s.val
  else if s.val < 71934 then 0xf0000 + (s.val - 6400)
  else 0x100000 + (s.val - 71934)

theorem slot_private (s : Slot) : PrivateUse (slotCode s) := by
  have hs := s.isLt
  unfold slotCode PrivateUse
  split
  · omega
  · split <;> omega

theorem slot_valid (s : Slot) : (slotCode s).isValidChar := by
  have h := slot_private s
  unfold PrivateUse at h
  unfold Nat.isValidChar
  omega

def slotChar (s : Slot) : PrivateChar :=
  ⟨Char.ofNat (slotCode s), by rw [ofNat_exact (slot_valid s)]; exact slot_private s⟩

theorem slotChar_code (s : Slot) : (slotChar s).val.toNat = slotCode s :=
  ofNat_exact (slot_valid s)

def rank (n : Nat) : Nat :=
  if n < 0xf0000 then n - 0xe000
  else if n < 0x100000 then 6400 + (n - 0xf0000)
  else 71934 + (n - 0x100000)

theorem rank_bound {n : Nat} (h : PrivateUse n) : rank n < 137468 := by
  unfold PrivateUse at h
  unfold rank
  split
  · omega
  · split <;> omega

def charSlot (c : PrivateChar) : Slot :=
  ⟨rank c.val.toNat, rank_bound c.property⟩

theorem charSlot_slotChar (s : Slot) : charSlot (slotChar s) = s := by
  apply Fin.ext
  change rank (slotChar s).val.toNat = s.val
  rw [slotChar_code]
  unfold slotCode
  split
  · unfold rank
    split <;> omega
  · split <;> unfold rank <;> split
    all_goals first | omega | split <;> omega

theorem slotChar_charSlot (c : PrivateChar) : slotChar (charSlot c) = c := by
  apply Subtype.ext
  apply Char.toNat_inj.mp
  rw [slotChar_code]
  have h := c.property
  unfold PrivateUse at h
  have hidx : (charSlot c).val = rank c.val.toNat := rfl
  unfold rank at hidx
  unfold slotCode
  split at hidx
  · split <;> omega
  · split at hidx <;> split
    all_goals first | omega | split <;> omega

theorem slot_bijection : Function.Injective slotChar ∧ Function.Surjective slotChar :=
  ⟨Function.LeftInverse.injective charSlot_slotChar,
   Function.RightInverse.surjective slotChar_charSlot⟩

/-- Strictly read one private-use slot. Well-formed scalars outside the three
areas are also rejected. -/
def readSlot (xs : List Nat) : Option (Slot × List Nat) :=
  match read xs with
  | none => none
  | some (c, tail) =>
    if h : PrivateUse c.toNat then some (charSlot ⟨c, h⟩, tail) else none

theorem readSlot_iff (xs : List Nat) (s : Slot) (tail : List Nat) :
    readSlot xs = some (s, tail) ↔ xs = units (slotChar s).val ++ tail := by
  constructor
  · intro hr
    unfold readSlot at hr
    cases hx : read xs with
    | none => simp [hx] at hr
    | some out =>
      rcases out with ⟨c, rest⟩
      simp only [hx] at hr
      split at hr
      · cases hr
        rw [slotChar_charSlot]
        exact (read_iff _ _ _).mp hx
      · contradiction
  · rintro rfl
    simp only [readSlot, read_units_append, dite_eq_left (slotChar s).property]
    rw [charSlot_slotChar]

end TokenLib.ScalarAtlas
