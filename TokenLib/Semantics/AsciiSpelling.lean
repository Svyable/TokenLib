-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ScalarAtlas

/-!
# A printable ASCII spelling for arbitrary Unicode text

One backslash introduces an escape. A pair spells a literal backslash,
and a braced uppercase hexadecimal scalar follows a backslash and a
lowercase u. Pass all other printable ASCII through unchanged. For example,
π becomes \u{3C0}, but the literal seven-character escape becomes \\u{3C0}.
The codec never normalizes, segments or assigns model vocabulary IDs.
-/

namespace TokenLib.AsciiSpelling

abbrev Printable (c : Char) : Prop := 32 ≤ c.toNat ∧ c.toNat ≤ 126

private def digit (n : Nat) : Char := Char.ofNat (if n < 10 then n + 48 else n + 55)

private def value (c : Char) : Nat :=
  if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 55

private theorem digit_ok (n : Nat) (hn : n < 16) :
    Printable (digit n) ∧ digit n ≠ '}' ∧ value (digit n) = n := by
  have hv : (if n < 10 then n + 48 else n + 55).isValidChar := by
    unfold Nat.isValidChar
    split <;> omega
  have he : (digit n).toNat = (if n < 10 then n + 48 else n + 55) :=
    ScalarAtlas.ofNat_exact hv
  have hp : Printable (digit n) := by
    unfold Printable
    rw [he]
    split <;> omega
  refine ⟨hp, ?_, ?_⟩
  · intro h
    rw [h] at he
    change 125 = _ at he
    split at he <;> omega
  · unfold value
    rw [he]
    split <;> split <;> omega

private def digits (n : Nat) : List Char :=
  if n < 16 then [digit n] else digits (n / 16) ++ [digit (n % 16)]
termination_by n
decreasing_by omega

private theorem digits_printable (n : Nat) (c : Char) (hc : c ∈ digits n) : Printable c := by
  rw [digits] at hc
  split at hc
  · rename_i hn
    rw [List.mem_singleton] at hc
    exact hc.symm ▸ (digit_ok _ hn).1
  · rcases List.mem_append.mp hc with h | h
    · exact digits_printable _ _ h
    · rw [List.mem_singleton] at h
      exact h.symm ▸ (digit_ok _ (Nat.mod_lt n (by decide : 0 < 16))).1
termination_by n
decreasing_by omega

/-- One scalar. Braces delimit the shortest nonempty hexadecimal numeral. -/
def atom (c : Char) : List Char :=
  if c = '\\' then ['\\', '\\']
  else if Printable c then [c]
  else ['\\', 'u', '{'] ++ digits c.toNat ++ ['}']

/-- Encode a scalar sequence in logical order. -/
def encode (xs : List Char) : List Char := xs.flatMap atom

theorem encode_append (xs ys : List Char) :
    encode (xs ++ ys) = encode xs ++ encode ys := by
  simp [encode]

theorem encode_printable (xs : List Char) (c : Char) (hc : c ∈ encode xs) : Printable c := by
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hc
  unfold atom at hd
  split at hd
  · simp at hd
    subst c
    decide
  · split at hd
    · simp at hd
      subst c
      assumption
    · rw [List.mem_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((h | h) | rfl)
      · simp at h
        rcases h with rfl | rfl | rfl <;> decide
      · exact digits_printable _ _ h
      · decide

private theorem length_le (xs : List Char) : xs.length ≤ (encode xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons c xs ih =>
    have h : 1 ≤ (atom c).length := by
      unfold atom
      split
      · simp
      · split <;> simp
    change xs.length + 1 ≤ (atom c ++ encode xs).length
    rw [List.length_append]
    omega

/- These internal readers need only recognize genuine spellings. The final
equality check rejects every other input, including lowercase digits, leading
zeros, escaped printable literals and malformed Unicode. Cap the accumulator
before each step so an adversarially long numeral cannot grow unbounded. -/
private def readHex (n : Nat) : List Char → Option (Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '}' then
      if n.isValidChar then some (Char.ofNat n, cs) else none
    else if n < 0x110000 then readHex (16 * n + value c) cs else none

private theorem read_digits (n : Nat) (hn : n < 0x110000) (tail : List Char) :
    readHex 0 (digits n ++ tail) = readHex n tail := by
  rw [digits]
  split
  · rename_i h
    obtain ⟨_, hne, he⟩ := digit_ok n h
    simp [readHex, hne, he]
  · obtain ⟨_, hne, he⟩ := digit_ok (n % 16) (by omega)
    rw [List.append_assoc, read_digits (n / 16) (by omega), List.cons_append, List.nil_append,
      readHex, ite_eq_right hne, ite_eq_left (by omega), he]
    rw [show 16 * (n / 16) + n % 16 = n by omega]
termination_by n
decreasing_by omega

private def readEscape : List Char → Option (Char × List Char)
  | '\\' :: cs => some ('\\', cs)
  | 'u' :: '{' :: cs => readHex 0 cs
  | _ => none

private def read : List Char → Option (Char × List Char)
  | [] => none
  | c :: cs => if c = '\\' then readEscape cs else some (c, cs)

private theorem read_atom (c : Char) (tail : List Char) :
    read (atom c ++ tail) = some (c, tail) := by
  have hv : c.toNat.isValidChar := c.valid
  have hn : c.toNat < 0x110000 := by unfold Nat.isValidChar at hv; omega
  unfold atom
  split
  · subst c
    rfl
  · rename_i h
    split
    · simp [read, h]
    · rw [List.append_assoc, List.append_assoc]
      change readHex 0 (digits c.toNat ++ '}' :: tail) = _
      rw [read_digits _ hn, readHex, ite_eq_left rfl, ite_eq_left hv, Char.ofNat_toNat]

/-- No spelling can consume part of a following scalar's spelling. -/
theorem atom_unique (c d : Char) (xs ys : List Char) :
    atom c ++ xs = atom d ++ ys ↔ c = d ∧ xs = ys := by
  constructor
  · intro h
    have he := congrArg read h
    simpa only [read_atom, Option.some.injEq, Prod.mk.injEq] using he
  · rintro ⟨rfl, rfl⟩
    rfl

private def run : Nat → List Char → List Char → Option (List Char)
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | k + 1, c :: cs, acc =>
    match read (c :: cs) with
    | some (d, tail) => run k tail (d :: acc)
    | none => none

private theorem run_encode (xs : List Char) (k : Nat) (hk : xs.length ≤ k) (acc : List Char) :
    run k (encode xs) acc = some (acc.reverse ++ xs) := by
  induction xs generalizing k acc with
  | nil => simp [encode, run]
  | cons c xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      change run (k + 1) (atom c ++ encode xs) acc = _
      have hr := read_atom c (encode xs)
      cases he : atom c ++ encode xs with
      | nil => rw [he] at hr; contradiction
      | cons d ds =>
        rw [he] at hr
        rw [run, hr]
        simpa using ih k (by simpa using hk) (c :: acc)

/-- Accept precisely the canonical spelling of a Unicode scalar sequence. -/
def decode (s : List Char) : Option (List Char) :=
  match run s.length s [] with
  | none => none
  | some xs => if encode xs = s then some xs else none

theorem decode_encode (xs : List Char) : decode (encode xs) = some xs := by
  simp [decode, run_encode xs _ (length_le xs)]

theorem decode_iff (s xs : List Char) : decode s = some xs ↔ s = encode xs := by
  constructor
  · unfold decode
    split
    · intro h; contradiction
    · split
      · rename_i he
        intro h
        cases h
        exact he.symm
      · intro h; contradiction
  · rintro rfl
    exact decode_encode xs

theorem encode_injective (xs ys : List Char) : encode xs = encode ys ↔ xs = ys := by
  constructor
  · intro h
    simpa only [decode_encode, Option.some.injEq] using congrArg decode h
  · exact congrArg encode

/-- Exact cost in literal exceptions. Only the backslash changes among the
95 printable ASCII characters. -/
theorem literal_singleton_iff (c : Char) : encode [c] = [c] ↔ Printable c ∧ c ≠ '\\' := by
  constructor
  · intro he
    refine ⟨encode_printable [c] c (he.symm ▸ List.mem_singleton_self c), ?_⟩
    rintro rfl
    contradiction
  · rintro ⟨hp, hn⟩
    simp [encode, atom, hp, hn]

/-- A lossless compositional encoder into printable ASCII must change a
printable literal. Otherwise it fixes every possible output, including its
encoding of π. No prefix-code assumption is needed. -/
theorem escape_necessary (E : List Char → List Char) (hinj : Function.Injective E)
    (hempty : E [] = []) (happend : ∀ xs ys, E (xs ++ ys) = E xs ++ E ys)
    (hprint : ∀ xs c, c ∈ E xs → Printable c) :
    ∃ c, Printable c ∧ E [c] ≠ [c] := by
  apply Classical.byContradiction
  intro hn
  have hfix (xs : List Char) (hp : ∀ c, c ∈ xs → Printable c) : E xs = xs := by
    induction xs with
    | nil => exact hempty
    | cons c cs ih =>
      have hc : E [c] = [c] :=
        Classical.byContradiction fun h => hn ⟨c, hp c (List.mem_cons_self ..), h⟩
      change E ([c] ++ cs) = _
      rw [happend, hc, ih fun d hd => hp d (List.mem_cons_of_mem c hd)]
      rfl
  have he : E ['π'] = ['π'] := hinj (hfix (E ['π']) (hprint _))
  exact (by decide : ¬Printable 'π') (hprint _ _ (he.symm ▸ List.mem_singleton_self 'π'))
end TokenLib.AsciiSpelling
