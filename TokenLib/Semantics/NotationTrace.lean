-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Notation

/-!
# Source spans and nested script scope

Offsets are half-open, zero-based Unicode scalar and UTF-8 ranges. Depth is
measured before consuming the token. A script marker applies to the next atom
or group, across ASCII blanks and comments. A glyph's intrinsic compatibility
tag takes precedence for its own row. Ill-formed input is still data.
-/

namespace TokenLib.Notation

inductive Script where
  | plain | sub | sup
  deriving Repr, DecidableEq

structure Scope where
  groups : List Script := []
  pending : Script := .plain
  deriving Repr, DecidableEq

def trivia (t : Token) : Bool :=
  match t.kind with
  | .comment => true
  | .space => t.spelling ∈ [[' '], ['\t'], ['\n'], ['\r']]
  | _ => false

def context (s : Scope) (t : Token) : Script :=
  let outer := s.groups.headD .plain
  match t.kind with
  | .subGlyph => .sub
  | .supGlyph => .sup
  | .closeGroup | .subMark | .supMark => outer
  | _ => if trivia t ∨ s.pending = .plain then outer else s.pending

def advance (s : Scope) (t : Token) : Scope :=
  match t.kind with
  | .openGroup => ⟨context s t :: s.groups, .plain⟩
  | .closeGroup => ⟨s.groups.tail, .plain⟩
  | .subMark => { s with pending := .sub }
  | .supMark => { s with pending := .sup }
  | _ => if trivia t then s else { s with pending := .plain }

/-- Braces concealed inside a control symbol or comment cannot change grouping. -/
inductive Balanced : List Token → Prop where
  | empty : Balanced []
  | atom (t : Token) (h : t.kind ≠ .openGroup) (h' : t.kind ≠ .closeGroup) : Balanced [t]
  | group (a b : Token) (xs : List Token) (ha : a.kind = .openGroup)
      (hb : b.kind = .closeGroup) (inner : Balanced xs) : Balanced (a :: xs ++ [b])
  | join (xs ys : List Token) (hx : Balanced xs) (hy : Balanced ys) : Balanced (xs ++ ys)

theorem balanced_restores {ts : List Token} (h : Balanced ts) (s : Scope) :
    (ts.foldl advance s).groups = s.groups := by
  induction h generalizing s with
  | empty => rfl
  | atom t h h' =>
    cases t with
    | mk k cs =>
      cases k <;> simp_all [advance, trivia] <;> split <;> rfl
  | group a b xs ha hb _ ih =>
    simp only [List.cons_append, List.foldl_cons, List.foldl_append, List.foldl_nil]
    have hc (r : Scope) : (advance r b).groups = r.groups.tail := by simp [advance, hb]
    rw [hc, ih]
    simp [advance, ha]
  | join xs ys _ _ ihx ihy => rw [List.foldl_append, ihy, ihx]

theorem script_group (s : Scope) (a b : Token) (xs : List Token)
    (ha : a.kind = .openGroup) (hb : b.kind = .closeGroup) (h : Balanced xs) :
    ((a :: xs ++ [b]).foldl advance s) = { s with pending := .plain } := by
  simp only [List.cons_append, List.foldl_cons, List.foldl_append, List.foldl_nil]
  have hc (r : Scope) : advance r b = ⟨r.groups.tail, .plain⟩ := by simp [advance, hb]
  rw [hc, balanced_restores h]
  simp [advance, ha]

structure Row where
  token : Token
  first : Nat
  last : Nat
  byteStart : Nat
  byteEnd : Nat
  depth : Nat
  script : Script
  deriving Repr, DecidableEq

def width (t : Token) : Nat := (String.ofList t.spelling).utf8ByteSize

def annotate : Scope → Nat → Nat → List Token → List Row
  | _, _, _, [] => []
  | s, i, b, t :: ts =>
    ⟨t, i, i + t.spelling.length, b, b + width t, s.groups.length, context s t⟩ ::
      annotate (advance s t) (i + t.spelling.length) (b + width t) ts

theorem project (s : Scope) (i b : Nat) (ts : List Token) :
    (annotate s i b ts).map Row.token = ts := by
  induction ts generalizing s i b with
  | nil => rfl
  | cons t ts ih => simp only [annotate, List.map_cons, ih]

def trace (m : Mode) (xs : List Char) : List Row := annotate {} 0 0 (tokenize m xs)

def verify (m : Mode) (xs : List Char) (rs : List Row) : Bool :=
  let ts := rs.map Row.token
  check m xs ts && decide (rs = annotate {} 0 0 ts)

theorem verify_iff (m : Mode) (xs : List Char) (rs : List Row) :
    verify m xs rs = true ↔ rs = trace m xs := by
  simp only [verify, Bool.and_eq_true, check_iff, decide_eq_true_eq, trace]
  constructor
  · rintro ⟨h, hr⟩
    rwa [h] at hr
  · rintro rfl
    simp only [project, and_self]

/-- Each interval begins at the previous end, strictly advances in both
coordinate systems, and the last ends at the supplied terminal offsets. -/
def Covers : List Row → Nat → Nat → Nat → Nat → Prop
  | [], i, b, j, e => i = j ∧ b = e
  | r :: rs, i, b, j, e =>
    r.first = i ∧ r.byteStart = b ∧ i < r.last ∧ b < r.byteEnd ∧
    Covers rs r.last r.byteEnd j e

theorem covers_annotate (s : Scope) (i b : Nat) (ts : List Token)
    (h : ∀ t ∈ ts, t.spelling ≠ []) :
    Covers (annotate s i b ts) i b (i + (decode ts).length)
      (b + (String.ofList (decode ts)).utf8ByteSize) := by
  induction ts generalizing s i b with
  | nil => simp [annotate, Covers, decode]
  | cons t ts ih =>
    obtain ⟨hne, ht⟩ := List.forall_mem_cons.mp h
    have hw : 0 < width t := by
      apply Nat.pos_of_ne_zero
      intro he
      have hstr := String.utf8ByteSize_eq_zero_iff.mp he
      apply hne
      simpa using congrArg String.toList hstr
    have hn := List.length_pos_iff.mpr hne
    rw [annotate, Covers]
    refine ⟨rfl, rfl, Nat.lt_add_of_pos_right hn, Nat.lt_add_of_pos_right hw, ?_⟩
    simpa only [decode, List.flatMap_cons, List.length_append, String.ofList_append,
      String.utf8ByteSize_append, width, Nat.add_assoc] using
      ih (advance s t) (i + t.spelling.length) (b + width t) ht

theorem verified_coverage (m : Mode) (s : String) (rs : List Row)
    (h : verify m s.toList rs = true) :
    String.ofList (decode (rs.map Row.token)) = s ∧
    Covers rs 0 0 s.toList.length s.utf8ByteSize := by
  rw [(verify_iff _ _ _).mp h, trace, project]
  refine ⟨exact_string _ _, ?_⟩
  simpa only [decode_tokenize, String.ofList_toList, Nat.zero_add] using
    covers_annotate {} 0 0 (tokenize m s.toList) (partition m s.toList).1

end TokenLib.Notation
