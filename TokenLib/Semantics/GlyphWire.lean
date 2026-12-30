-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ScalarAtlas

/-!
# Distinguishing private-use glyphs from literal characters

An unescaped private-use scalar names a custom slot. Prefixing that scalar
with a backslash quotes the literal character. A literal backslash doubles.
All other characters pass through unchanged, including combining marks,
variation selectors and joiners. Only these two kinds of quoting are valid.

This format preserves *which slots were used*. An external dictionary still
supplies each slot's meaning, artwork and textual expansion.
-/

namespace TokenLib.GlyphWire

open ScalarAtlas

/-- Left for literal input, right for a reference to a custom glyph. -/
abbrev Atom := Char ⊕ Slot

abbrev Quoted (c : Char) : Prop := c = '\\' ∨ PrivateUse c.toNat

def code : Atom → List Char
  | .inl c => if Quoted c then ['\\', c] else [c]
  | .inr s => [(slotChar s).val]

def encode (xs : List Atom) : List Char := xs.flatMap code

/-- Reading a character without a preceding escape. -/
private def bare (c : Char) : Atom :=
  if h : PrivateUse c.toNat then .inr (charSlot ⟨c, h⟩) else .inl c

/-- Reject dangling escapes and quoting of ordinary characters. -/
def decode : List Char → Option (List Atom)
  | [] => some []
  | c :: rest =>
    if c = '\\' then
      match rest with
      | [] => none
      | d :: tail =>
        if Quoted d then (decode tail).map (.inl d :: ·) else none
    else (decode rest).map (bare c :: ·)

theorem encode_append (xs ys : List Atom) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  simp [encode]

theorem slot_singleton (s : Slot) :
    encode [.inr s] = [(slotChar s).val] := rfl

theorem literal_singleton_iff (c : Char) :
    encode [.inl c] = [c] ↔ c ≠ '\\' ∧ ¬PrivateUse c.toNat := by
  have h : encode [.inl c] = [c] ↔ ¬Quoted c := by
    by_cases hc : Quoted c <;> simp [encode, code, hc]
  exact h.trans not_or

private theorem encode_cons (a : Atom) (xs : List Atom) :
    encode (a :: xs) = code a ++ encode xs := rfl

private theorem code_bare {c : Char} (hc : c ≠ '\\') : code (bare c) = [c] := by
  unfold bare
  split
  · rw [code, slotChar_charSlot]
  · rename_i hp
    simp [code, Quoted, hc, hp]

private theorem read_code (a : Atom) (tail : List Char) :
    decode (code a ++ tail) = (decode tail).map (a :: ·) := by
  cases a with
  | inl c =>
    by_cases h : Quoted c
    · simp [code, h, decode]
    · obtain ⟨hc, hp⟩ := not_or.mp h
      rw [code, ite_eq_right h]
      change decode (c :: tail) = _
      rw [decode.eq_def]
      simp [hc, bare, hp]
  | inr s =>
    have hs : (slotChar s).val ≠ '\\' := by
      intro he
      have hp := (slotChar s).property
      rw [he] at hp
      exact (by decide : ¬PrivateUse '\\'.toNat) hp
    change decode ((slotChar s).val :: tail) = _
    rw [decode.eq_def]
    simp [hs, bare, (slotChar s).property]
    change (decode tail).map (Sum.inr (charSlot (slotChar s)) :: ·) = _
    rw [charSlot_slotChar]

theorem decode_encode (xs : List Atom) : decode (encode xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [encode_cons, read_code, ih]; rfl

theorem encode_injective : Function.Injective encode := by
  intro xs ys he
  exact Option.some.inj (by rw [← decode_encode xs, he, decode_encode])

private theorem decode_sound (xs : List Char) (ys : List Atom)
    (h : decode xs = some ys) : xs = encode ys := by
  cases xs with
  | nil =>
    rw [decode] at h
    cases h
    rfl
  | cons c rest =>
    rw [decode.eq_def] at h
    simp only at h
    split at h
    · rename_i hc
      subst c
      cases rest with
      | nil => contradiction
      | cons d tail =>
        change (if Quoted d then (decode tail).map (.inl d :: ·) else none) = some ys at h
        split at h
        · rename_i hd
          obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [encode_cons, code, ite_eq_left hd, ← decode_sound tail zs hz]
          rfl
        · contradiction
    · rename_i hc
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [encode_cons, code_bare hc, ← decode_sound rest zs hz]
      rfl
termination_by structural xs

/-- Successful decoding characterizes the exact transmitted spelling. -/
theorem decode_iff (xs : List Char) (ys : List Atom) :
    decode xs = some ys ↔ xs = encode ys :=
  ⟨decode_sound xs ys, by rintro rfl; exact decode_encode ys⟩

/-- If every custom slot keeps its one-character spelling, at least one
non-private literal must change. Otherwise every possible output is already
occupied by a string of ordinary literals and custom glyphs, leaving no
encoding for even a single literal private-use character. The backslash in
this format attains the one-exception bound by `literal_singleton_iff`. -/
theorem escape_necessary (E : List Atom → List Char) (hinj : Function.Injective E)
    (hempty : E [] = []) (happend : ∀ xs ys, E (xs ++ ys) = E xs ++ E ys)
    (hslot : ∀ s : Slot, E [.inr s] = [(slotChar s).val]) :
    ∃ c : Char, ¬PrivateUse c.toNat ∧ E [.inl c] ≠ [c] := by
  apply Classical.byContradiction
  intro hn
  have hbare (c : Char) : E [bare c] = [c] := by
    unfold bare
    split
    · rw [hslot, slotChar_charSlot]
    · rename_i hp
      exact Classical.byContradiction fun h => hn ⟨c, hp, h⟩
  have hcover (cs : List Char) : E (cs.map bare) = cs := by
    induction cs with
    | nil => exact hempty
    | cons c cs ih =>
      change E ([bare c] ++ cs.map bare) = c :: cs
      rw [happend, hbare, ih]
      rfl
  let p := slotChar ⟨0, by decide⟩
  let xs : List Atom := [.inl p.val]
  have he : (E xs).map bare = xs := hinj (hcover (E xs))
  have hm : Sum.inl p.val ∈ (E xs).map bare := by rw [he]; exact List.mem_cons_self
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hm
  unfold bare at hc
  split at hc
  · contradiction
  · rename_i hp
    exact hp ((Sum.inl.inj hc).symm ▸ p.property)

end TokenLib.GlyphWire
