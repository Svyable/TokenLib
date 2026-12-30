-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.NotationData

/-!
# A lossless, source-level notation tokenizer

The input alphabet consists of Unicode scalars. Text mode never interprets
punctuation. LaTeX mode uses fixed ASCII control letters, one-scalar escapes
and percent comments ending *before* CR or LF. Every other piece consumes
one scalar. No expansion, case folding, normalization or whitespace erasure.
This deliberately operates before typesetting, with no TeX engine state.

Each step consumes a mandatory scalar and a bounded extension. A separate
checker recurses on an untrusted list of tokens and checks the next piece
against the remaining source. Even a perfectly reconstructing segmentation
can fail this check, for example by cutting a control word short.
-/

namespace TokenLib.Notation

inductive Mode where
  | text | latex
  deriving Repr, DecidableEq

inductive Kind where
  | controlWord | controlSymbol | comment | danglingEscape
  | openGroup | closeGroup | subMark | supMark | mathShift | align | parameter | tie
  | space | invisible | combining | subGlyph | supGlyph | scalar
  deriving Repr, DecidableEq

structure Token where
  kind : Kind
  spelling : List Char
  deriving Repr, DecidableEq

private def inRanges (n : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.any fun r => r.1 ≤ n && n ≤ r.2

/-- UCD category hints are data. A compatibility tag does not establish
that the author intended a mathematical exponent or index. -/
def scalarKind (c : Char) : Kind :=
  let n := c.toNat
  if inRanges n Data.space then .space
  else if inRanges n Data.invisible then .invisible
  else if n < 0xaa then .scalar
  else if inRanges n Data.subGlyph then .subGlyph
  else if inRanges n Data.supGlyph then .supGlyph
  else if inRanges n Data.combining then .combining
  else .scalar

def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def body (c : Char) : Bool := c != '\n' && c != '\r'

/-- The extension length excludes the mandatory first scalar. -/
def rule (m : Mode) (c : Char) (rest : List Char) : Kind × Nat :=
  match m, c with
  | .latex, '\\' =>
    match rest with
    | [] => (.danglingEscape, 0)
    | d :: ds => if letter d then (.controlWord, 1 + (ds.takeWhile letter).length)
                 else (.controlSymbol, 1)
  | .latex, '%' => (.comment, (rest.takeWhile body).length)
  | .latex, '{' => (.openGroup, 0)
  | .latex, '}' => (.closeGroup, 0)
  | .latex, '_' => (.subMark, 0)
  | .latex, '^' => (.supMark, 0)
  | .latex, '$' => (.mathShift, 0)
  | .latex, '&' => (.align, 0)
  | .latex, '#' => (.parameter, 0)
  | .latex, '~' => (.tie, 0)
  | _, _ => (scalarKind c, 0)

def step (m : Mode) (c : Char) (rest : List Char) : Token × List Char :=
  let (k, n) := rule m c rest
  (⟨k, c :: rest.take n⟩, rest.drop n)

theorem step_split (m : Mode) (c : Char) (rest : List Char) :
    (step m c rest).1.spelling ++ (step m c rest).2 = c :: rest := by
  simp [step]

theorem step_progress (m : Mode) (c : Char) (rest : List Char) :
    (step m c rest).1.spelling ≠ [] ∧ (step m c rest).2.length < (c :: rest).length := by
  simp [step]
  omega

def tokenize (m : Mode) : List Char → List Token
  | [] => []
  | c :: rest => (step m c rest).1 :: tokenize m (step m c rest).2
termination_by xs => xs.length
decreasing_by exact (step_progress _ _ _).2

def decode (ts : List Token) : List Char := ts.flatMap Token.spelling

theorem decode_tokenize (m : Mode) (xs : List Char) : decode (tokenize m xs) = xs := by
  induction xs using tokenize.induct m with
  | case1 => rw [tokenize]; rfl
  | case2 c rest ih =>
    rw [tokenize, decode, List.flatMap_cons, ← decode, ih, step_split]

theorem exact_string (m : Mode) (s : String) :
    String.ofList (decode (tokenize m s.toList)) = s := by
  rw [decode_tokenize, String.ofList_toList]

theorem same_tokens_iff (m : Mode) (xs ys : List Char) :
    tokenize m xs = tokenize m ys ↔ xs = ys := by
  constructor
  · intro h
    simpa only [decode_tokenize] using congrArg decode h
  · exact congrArg (tokenize m)

theorem partition (m : Mode) (xs : List Char) :
    (∀ t ∈ tokenize m xs, t.spelling ≠ []) ∧ (tokenize m xs).length ≤ xs.length := by
  induction xs using tokenize.induct m with
  | case1 => simp [tokenize]
  | case2 c rest ih =>
    rw [tokenize]
    obtain ⟨hn, hl⟩ := step_progress m c rest
    constructor
    · exact List.forall_mem_cons.mpr ⟨hn, ih.1⟩
    · rw [List.length_cons]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih.2 hl)

/-- A certificate must cover exactly the source, with the correct lexical
kinds and maximal extents. No backtracking or enumeration of segmentations. -/
def check (m : Mode) : List Char → List Token → Bool
  | [], [] => true
  | c :: rest, t :: ts =>
    decide (t = (step m c rest).1) && check m (step m c rest).2 ts
  | _, _ => false

theorem check_iff (m : Mode) (xs : List Char) (ts : List Token) :
    check m xs ts = true ↔ ts = tokenize m xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [check, tokenize]
  | cons t ts ih =>
    cases xs with
    | nil => simp [check, tokenize]
    | cons c rest => rw [check, tokenize, List.cons.injEq, Bool.and_eq_true,
        decide_eq_true_eq, ih]

theorem accepted_iff (m : Mode) (xs : List Char) (ts : List Token) :
    check m xs ts = true ↔ decode ts = xs ∧ tokenize m (decode ts) = ts := by
  rw [check_iff]
  constructor
  · rintro rfl
    simp only [decode_tokenize, and_self]
  · rintro ⟨h, ht⟩
    exact ht.symm.trans (congrArg (tokenize m) h)

theorem unique_certificate (m : Mode) (xs : List Char) (ts us : List Token)
    (ht : check m xs ts = true) (hu : check m xs us = true) : ts = us :=
  ((check_iff _ _ _).mp ht).trans ((check_iff _ _ _).mp hu).symm

/-- Any given in-order split of an accepted stream is a split of the
original scalar sequence and hence an exact UTF-8 byte boundary. -/
theorem certified_cut (m : Mode) (s : String) (left right : List Token)
    (h : check m s.toList (left ++ right) = true) :
    String.ofList (decode left) ++ String.ofList (decode right) = s ∧
    (String.ofList (decode left)).utf8ByteSize +
      (String.ofList (decode right)).utf8ByteSize = s.utf8ByteSize := by
  have hd := ((accepted_iff _ _ _).mp h).1
  rw [decode, List.flatMap_append] at hd
  have hs : String.ofList (decode left) ++ String.ofList (decode right) = s := by
    rw [← String.ofList_append, decode, decode, hd, String.ofList_toList]
  exact ⟨hs, by rw [← String.utf8ByteSize_append, hs]⟩

end TokenLib.Notation
