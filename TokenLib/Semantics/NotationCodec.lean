-- SPDX-License-Identifier: 0BSD
import Std
import Lean.Elab.Tactic.Omega

/-!
# Reversible source-level notation lexer

The alphabet is Lean's Unicode scalar type Char. ASCII letters after a
backslash form one maximal control word; one other scalar after a backslash
forms a control symbol. A final backslash is retained as a dangling escape.
Literal braces and script markers get their own tags. A fixed finite table
annotates common encoded Unicode super/subscript scalars; it never rewrites
their spelling. All other scalars (including combining marks, ZWJ, CR/LF,
spaces and private use) are retained literally.

This is a deliberately fixed source notation grammar, not TeX's full category
code engine, Unicode normalization, parser, macro expansion, grapheme
segmentation, or equivalence of mathematical meanings.
-/

namespace TokenLib.NotationCodec

inductive ScriptSide where
  | super | sub
  deriving DecidableEq, Repr

/-- A selected mathematical script table, not automatic styling or normalization.
The minus sign is U+2212, matching the Unicode compatibility base. -/
def scriptInfo : Char → Option (ScriptSide × Char)
  | '⁰' => some (.super, '0')
  | '¹' => some (.super, '1')
  | '²' => some (.super, '2')
  | '³' => some (.super, '3')
  | '⁴' => some (.super, '4')
  | '⁵' => some (.super, '5')
  | '⁶' => some (.super, '6')
  | '⁷' => some (.super, '7')
  | '⁸' => some (.super, '8')
  | '⁹' => some (.super, '9')
  | '⁺' => some (.super, '+')
  | '⁻' => some (.super, '−')
  | '⁼' => some (.super, '=')
  | '⁽' => some (.super, '(')
  | '⁾' => some (.super, ')')
  | 'ⁱ' => some (.super, 'i')
  | 'ⁿ' => some (.super, 'n')
  | '₀' => some (.sub, '0')
  | '₁' => some (.sub, '1')
  | '₂' => some (.sub, '2')
  | '₃' => some (.sub, '3')
  | '₄' => some (.sub, '4')
  | '₅' => some (.sub, '5')
  | '₆' => some (.sub, '6')
  | '₇' => some (.sub, '7')
  | '₈' => some (.sub, '8')
  | '₉' => some (.sub, '9')
  | '₊' => some (.sub, '+')
  | '₋' => some (.sub, '−')
  | '₌' => some (.sub, '=')
  | '₍' => some (.sub, '(')
  | '₎' => some (.sub, ')')
  | 'ₐ' => some (.sub, 'a')
  | 'ₑ' => some (.sub, 'e')
  | 'ₒ' => some (.sub, 'o')
  | 'ₓ' => some (.sub, 'x')
  | 'ₔ' => some (.sub, 'ə')
  | 'ₕ' => some (.sub, 'h')
  | 'ₖ' => some (.sub, 'k')
  | 'ₗ' => some (.sub, 'l')
  | 'ₘ' => some (.sub, 'm')
  | 'ₙ' => some (.sub, 'n')
  | 'ₚ' => some (.sub, 'p')
  | 'ₛ' => some (.sub, 's')
  | 'ₜ' => some (.sub, 't')
  | 'ᵢ' => some (.sub, 'i')
  | 'ⱼ' => some (.sub, 'j')
  | 'ᵣ' => some (.sub, 'r')
  | 'ᵤ' => some (.sub, 'u')
  | 'ᵥ' => some (.sub, 'v')
  | 'ᵦ' => some (.sub, 'β')
  | 'ᵧ' => some (.sub, 'γ')
  | 'ᵨ' => some (.sub, 'ρ')
  | 'ᵩ' => some (.sub, 'φ')
  | 'ᵪ' => some (.sub, 'χ')
  | _ => none

inductive Token where
  | scalar (c : Char)
  | openBrace | closeBrace | subMarker | superMarker
  | script (raw base : Char) (side : ScriptSide)
  | controlWord (head : Char) (tail : List Char)
  | controlSymbol (c : Char)
  | danglingEscape
  deriving DecidableEq, Repr

def spelling : Token → List Char
  | .scalar c => [c]
  | .openBrace => ['{']
  | .closeBrace => ['}']
  | .subMarker => ['_']
  | .superMarker => ['^']
  | .script raw _ _ => [raw]
  | .controlWord head tail => '\\' :: head :: tail
  | .controlSymbol c => ['\\', c]
  | .danglingEscape => ['\\']

def decode (ts : List Token) : List Char := ts.flatMap spelling

theorem decode_append (a b : List Token) :
    decode (a ++ b) = decode a ++ decode b := by
  simp [decode]

theorem spelling_nonempty (t : Token) : spelling t ≠ [] := by
  cases t <;> simp [spelling]

def asciiLetter (c : Char) : Bool :=
  decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def classify (c : Char) : Token :=
  if c = '{' then .openBrace
  else if c = '}' then .closeBrace
  else if c = '_' then .subMarker
  else if c = '^' then .superMarker
  else match scriptInfo c with
    | some (side, base) => .script c base side
    | none => .scalar c

theorem spelling_classify (c : Char) : spelling (classify c) = [c] := by
  unfold classify
  split
  · simp_all [spelling]
  · split
    · simp_all [spelling]
    · split
      · simp_all [spelling]
      · split
        · simp_all [spelling]
        · split <;> rfl

inductive State where
  | plain | slash
  | word (head : Char) (reverseTail : List Char)
  deriving DecidableEq, Repr

def pending : State → List Char
  | .plain => []
  | .slash => ['\\']
  | .word head rs => '\\' :: head :: rs.reverse

def finish : State → List Token
  | .plain => []
  | .slash => [.danglingEscape]
  | .word head rs => [.controlWord head rs.reverse]

def startScalar (c : Char) : List Token × State :=
  if c = '\\' then ([], .slash) else ([classify c], .plain)

def step : State → Char → List Token × State
  | .plain, c => startScalar c
  | .slash, c =>
      if asciiLetter c then ([], .word c []) else ([.controlSymbol c], .plain)
  | .word head rs, c =>
      if asciiLetter c then ([], .word head (c :: rs))
      else
        let r := startScalar c
        (.controlWord head rs.reverse :: r.1, r.2)

def scan : State → List Char → List Token
  | st, [] => finish st
  | st, c :: cs =>
      let r := step st c
      r.1 ++ scan r.2 cs

def encode (xs : List Char) : List Token := scan .plain xs

theorem decode_finish (st : State) : decode (finish st) = pending st := by
  cases st <;> simp [finish, decode, spelling, pending]

theorem startScalar_preserves (c : Char) :
    decode (startScalar c).1 ++ pending (startScalar c).2 = [c] := by
  unfold startScalar
  split <;> simp_all [decode, pending, spelling_classify]

theorem step_preserves (st : State) (c : Char) :
    decode (step st c).1 ++ pending (step st c).2 = pending st ++ [c] := by
  cases st with
  | plain =>
    simpa [step, pending] using startScalar_preserves c
  | slash =>
    simp only [step]
    split <;> simp [decode, pending, spelling]
  | word head rs =>
    simp only [step]
    split
    · simp [decode, pending, List.reverse_cons]
    · simp only [decode, List.flatMap_cons, spelling, List.cons_append]
      have h := startScalar_preserves c
      unfold decode at h
      change '\\' :: head :: ((rs.reverse ++ (startScalar c).1.flatMap spelling) ++
        pending (startScalar c).2) = '\\' :: head :: (rs.reverse ++ [c])
      rw [List.append_assoc, h]

theorem decode_scan (st : State) (xs : List Char) :
    decode (scan st xs) = pending st ++ xs := by
  induction xs generalizing st with
  | nil => simp [scan, decode_finish]
  | cons c cs ih =>
    simp only [scan, decode_append, ih]
    rw [← List.append_assoc, step_preserves]
    simp

/-- Exact reconstruction of every Unicode scalar, including malformed surface
syntax and terminal escapes. -/
theorem decode_encode (xs : List Char) : decode (encode xs) = xs := by
  simpa [encode, pending] using decode_scan .plain xs

theorem encode_injective {xs ys : List Char} (h : encode xs = encode ys) : xs = ys := by
  simpa [decode_encode] using congrArg decode h

/-- Canonical token streams are fixed points of re-encoding their spelling.
This gives unique tagged tokenization among canonical streams. -/
def Canonical (ts : List Token) : Prop := encode (decode ts) = ts

theorem encode_canonical (xs : List Char) : Canonical (encode xs) := by
  simp [Canonical, decode_encode]

theorem canonical_unique {a b : List Token} (ha : Canonical a) (hb : Canonical b)
    (h : decode a = decode b) : a = b := by
  unfold Canonical at ha hb
  rw [← ha, ← hb, h]

def offset (ts : List Token) (i : Nat) : Nat := (decode (ts.take i)).length

theorem split_spelling (ts : List Token) (i : Nat) :
    decode ts = decode (ts.take i) ++ decode (ts.drop i) := by
  rw [← decode_append, List.take_append_drop]

theorem offset_mono (ts : List Token) {i j : Nat} (h : i ≤ j) :
    offset ts i ≤ offset ts j := by
  have ht := List.take_prefix i (ts.take j)
  rw [List.take_take, Nat.min_eq_left h] at ht
  obtain ⟨rest, hr⟩ := ht
  unfold offset
  rw [← hr, decode_append, List.length_append]
  omega

theorem offset_last (xs : List Char) :
    offset (encode xs) (encode xs).length = xs.length := by
  simp [offset, decode_encode]

theorem encoded_split (xs : List Char) (i : Nat) :
    xs = decode ((encode xs).take i) ++ decode ((encode xs).drop i) := by
  simpa [decode_encode] using split_spelling (encode xs) i

/-- The literal spelling of every token is nonempty, so no empty fake token
can be generated. -/
theorem no_empty_token (xs : List Char) (t : Token) (_h : t ∈ encode xs) :
    spelling t ≠ [] := spelling_nonempty t


/-- A well-tagged control word consists of ASCII letters only. -/
def ValidState : State → Prop
  | .word h rs => asciiLetter h = true ∧ ∀ c ∈ rs, asciiLetter c = true
  | _ => True

def ValidToken : Token → Prop
  | .scalar c => c ≠ '\\' ∧ c ≠ '{' ∧ c ≠ '}' ∧ c ≠ '_' ∧ c ≠ '^' ∧
      scriptInfo c = none
  | .script raw base side => scriptInfo raw = some (side, base)
  | .controlWord h ts => asciiLetter h = true ∧ ∀ c ∈ ts, asciiLetter c = true
  | .controlSymbol c => asciiLetter c = false
  | _ => True

theorem classify_valid (c : Char) (hc : c ≠ '\\') : ValidToken (classify c) := by
  unfold classify
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · split
          · simp_all [ValidToken]
          · simp_all [ValidToken]

theorem startScalar_valid (c : Char) :
    ValidState (startScalar c).2 ∧ ∀ t ∈ (startScalar c).1, ValidToken t := by
  unfold startScalar
  split
  · simp [ValidState]
  · rename_i hc
    simp [ValidState, classify_valid c hc]

theorem finish_valid (st : State) (hs : ValidState st) :
    ∀ t ∈ finish st, ValidToken t := by
  cases st with
  | plain => simp [finish]
  | slash => simp [finish, ValidToken]
  | word head rs =>
    intro t hm
    have he : t = .controlWord head rs.reverse := by simpa [finish] using hm
    subst t
    simpa [ValidToken, ValidState] using hs

theorem step_valid (st : State) (c : Char) (hs : ValidState st) :
    ValidState (step st c).2 ∧ ∀ t ∈ (step st c).1, ValidToken t := by
  cases st with
  | plain => exact startScalar_valid c
  | slash =>
    simp only [step]
    split <;> simp_all [ValidState, ValidToken]
  | word head rs =>
    simp only [ValidState] at hs
    simp only [step]
    split
    · simp_all [ValidState]
    · obtain ⟨hv, ht⟩ := startScalar_valid c
      constructor
      · exact hv
      · intro t hm
        rcases List.mem_cons.mp hm with h | h
        · subst t
          simpa [ValidToken] using hs
        · exact ht t h

theorem scan_valid (st : State) (hs : ValidState st) (xs : List Char) :
    ∀ t ∈ scan st xs, ValidToken t := by
  induction xs generalizing st with
  | nil => exact finish_valid st hs
  | cons c cs ih =>
    have hv := step_valid st c hs
    intro t hm
    simp only [scan, List.mem_append] at hm
    exact hm.elim (hv.2 t) (ih _ hv.1 t)

theorem encode_valid (xs : List Char) :
    ∀ t ∈ encode xs, ValidToken t := scan_valid .plain trivial xs

theorem scan_word_cons_letter (head c : Char) (rs cs : List Char)
    (h : asciiLetter c = true) :
    scan (.word head rs) (c :: cs) = scan (.word head (c :: rs)) cs := by
  simp [scan, step, h]

theorem scan_word_cons_nonletter (head c : Char) (rs cs : List Char)
    (h : asciiLetter c = false) :
    scan (.word head rs) (c :: cs) =
      .controlWord head rs.reverse :: scan .plain (c :: cs) := by
  simp [scan, step, h]

theorem scan_word_letters (head : Char) (rs letters rest : List Char)
    (h : ∀ c ∈ letters, asciiLetter c = true) :
    scan (.word head rs) (letters ++ rest) =
      scan (.word head (letters.reverse ++ rs)) rest := by
  induction letters generalizing rs with
  | nil => simp
  | cons c cs ih =>
    rw [List.cons_append, scan_word_cons_letter head c rs _ (h c List.mem_cons_self)]
    rw [ih _ (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp [List.reverse_cons, List.append_assoc]

theorem encode_control_word_end (head : Char) (tail : List Char)
    (hh : asciiLetter head = true) (ht : ∀ c ∈ tail, asciiLetter c = true) :
    encode ('\\' :: head :: tail) = [.controlWord head tail] := by
  change scan .plain ('\\' :: head :: tail) = _
  simp only [scan, step, startScalar, List.nil_append, hh, ite_true]
  have h := scan_word_letters head [] tail [] ht
  simpa [scan, finish] using h


theorem encode_control_word_boundary (head : Char) (tail : List Char) (c : Char)
    (rest : List Char) (hh : asciiLetter head = true)
    (ht : ∀ d ∈ tail, asciiLetter d = true) (hc : asciiLetter c = false) :
    encode ('\\' :: head :: (tail ++ c :: rest)) =
      .controlWord head tail :: encode (c :: rest) := by
  change scan .plain ('\\' :: head :: (tail ++ c :: rest)) = _
  simp only [scan, step, startScalar, List.nil_append, hh, ite_true]
  rw [scan_word_letters head [] tail (c :: rest) ht]
  simp only [List.append_nil, scan_word_cons_nonletter _ _ _ _ hc, List.reverse_reverse]
  rfl

/-- Adjacent scalar offsets increase by exactly the spelling length. -/
theorem offset_succ_exact (ts : List Token) (i : Nat) (h : i < ts.length) :
    offset ts (i + 1) = offset ts i + (spelling ts[i]).length := by
  rw [offset, List.take_succ_eq_append_getElem h, decode_append, List.length_append]
  simp [offset, decode]

theorem offset_succ_strict (ts : List Token) (i : Nat) (h : i < ts.length) :
    offset ts i < offset ts (i + 1) := by
  rw [offset_succ_exact ts i h]
  have hp := List.length_pos_iff.mpr (spelling_nonempty ts[i])
  omega

/-- Actual source prefix at any ledger cut, not just equal lengths. -/
theorem source_prefix (xs : List Char) (i : Nat) :
    xs.take (offset (encode xs) i) = decode ((encode xs).take i) := by
  calc
    _ = (decode ((encode xs).take i) ++ decode ((encode xs).drop i)).take
          (offset (encode xs) i) := congrArg (fun zs => zs.take (offset (encode xs) i))
            (encoded_split xs i)
    _ = _ := by rw [offset, List.take_left]

def encodeString (s : String) : List Token := encode s.toList
def decodeString (ts : List Token) : String := String.ofList (decode ts)

theorem decodeString_encodeString (s : String) : decodeString (encodeString s) = s := by
  simp [decodeString, encodeString, decode_encode]

/-- Map the scalar cut to the original UTF-8 byte offset. -/
def byteOffset (ts : List Token) (i : Nat) : Nat :=
  (decodeString (ts.take i)).utf8ByteSize

theorem byteOffset_last (s : String) :
    byteOffset (encodeString s) (encodeString s).length = s.utf8ByteSize := by
  simp [byteOffset, decodeString_encodeString]

/-- Geek to Me's bounded Notation Lab hints (source pin ad00a85e).
These are display/input hints, not semantic equivalence and never used by
encoding, decoding, or assigning token identity. -/
def notationHint : Char → Option (String × String)
  | 'α' => some ("\\alpha", "\\alpha")
  | 'π' => some ("\\pi", "\\pi")
  | '∀' => some ("\\forall", "\\forall")
  | '∃' => some ("\\exists", "\\exists")
  | '∈' => some ("\\in", "\\in")
  | '∧' => some ("\\land", "\\and")
  | '→' => some ("\\to", "\\to")
  | 'ℕ' => some ("\\mathbb{N}", "\\nat")
  | '∑' => some ("\\sum", "\\sum")
  | '∫' => some ("\\int", "\\int")
  | _ => none

end TokenLib.NotationCodec
