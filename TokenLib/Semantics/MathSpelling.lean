-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.MathCompression

/-!
# An explicit math spelling convention

Use a shared key only in applications that accept this dictionary. No global
normalization, command expansion or substring rewriting inside comments.
-/

namespace TokenLib.MathCompression
open TokenLib.Notation (Token tokenize decode decode_tokenize)

/-- v1 display conventions, including package-dependent controls. -/
def aliases := "α:alpha β:beta γ:gamma δ:delta ε:varepsilon ϵ:epsilon ζ:zeta η:eta θ:theta ϑ:vartheta ι:iota κ:kappa λ:lambda μ:mu ν:nu ξ:xi π:pi ϖ:varpi ρ:rho ϱ:varrho σ:sigma ς:varsigma τ:tau υ:upsilon φ:varphi ϕ:phi χ:chi ψ:psi ω:omega Γ:Gamma Δ:Delta Θ:Theta Λ:Lambda Ξ:Xi Π:Pi Σ:Sigma Υ:Upsilon Φ:Phi Ψ:Psi Ω:Omega ∀:forall ∃:exists ∄:nexists ∈:in ∉:notin ∅:emptyset:varnothing ∩:cap ∪:cup ⊆:subseteq ⊂:subset ⊇:supseteq ⊃:supset ≤:le:leq ≥:ge:geq ≠:ne:neq ≈:approx ≡:equiv ∼:sim ∝:propto ×:times ÷:div ±:pm ∓:mp ∧:land:wedge ∨:lor:vee ¬:neg:lnot ∑:sum ∏:prod ∫:int ∂:partial ∇:nabla ∞:infty →:to:rightarrow ←:gets:leftarrow ↔:leftrightarrow ⇒:Rightarrow ⇔:Leftrightarrow ↦:mapsto ℕ:mathbb{N} ℝ:mathbb{R} ℂ:mathbb{C} ℚ:mathbb{Q} ℤ:mathbb{Z}"

def namedKeys : List Key := (aliases.splitOn " ").map fun entry =>
  let parts := entry.splitOn ":"
  ⟨(parts.headD "").toList, parts.tail.map (fun name => '\\' :: name.toList)⟩

def scriptKey (a : ScriptCodec.Tagged × Char) : Key :=
  let op := if a.1.1 = .sub then '_' else '^'
  ⟨[a.2], [[op, a.1.2], [op, '{', a.1.2, '}']]⟩

def dictionary : List Key := namedKeys ++ ScriptCodec.table.map scriptKey

def findPiece (book : List Key) (cs : List Char) : Option Piece := do
  let k ← book.find? (fun k => (forms k).contains cs)
  if h : cs ∈ forms k then
    return ⟨k, ⟨(forms k).idxOf cs, List.idxOf_lt_length_iff.mpr h⟩⟩
  else none

theorem findPiece_sound (book : List Key) (cs : List Char) (p : Piece)
    (h : findPiece book cs = some p) : spelling p = cs := by
  unfold findPiece at h
  cases he : book.find? (fun k => (forms k).contains cs) with
  | none => rw [he] at h; contradiction
  | some k =>
    simp only [he, bind, Option.bind] at h
    split at h
    · rename_i hm
      cases h
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm)
    · contradiction

/-- Prefer whole four-token spans, then two, then one. Preserve all unknown tokens. -/
def next (book : List Key) (t : Token) (ts : List Token) : Piece × Nat :=
  match findPiece book (decode (t :: ts.take 3)) with
  | some p => (p, 3)
  | none =>
    match findPiece book (decode (t :: ts.take 1)) with
    | some p => (p, 1)
    | none =>
      match findPiece book t.spelling with
      | some p => (p, 0)
      | none => (⟨⟨t.spelling, []⟩, ⟨0, Nat.zero_lt_one⟩⟩, 0)

theorem next_sound (book : List Key) (t : Token) (ts : List Token) :
    spelling (next book t ts).1 ++ decode (ts.drop (next book t ts).2) = decode (t :: ts) := by
  have splitAt (p : Piece) (n : Nat) (h : findPiece book (decode (t :: ts.take n)) = some p) :
      spelling p ++ decode (ts.drop n) = decode (t :: ts) := by
    rw [findPiece_sound _ _ _ h, decode, decode, ← List.flatMap_append, List.cons_append,
      List.take_append_drop]
    rfl
  unfold next
  split
  · exact splitAt _ 3 (by assumption)
  · split
    · exact splitAt _ 1 (by assumption)
    · split
      · rename_i p h
        change spelling p ++ decode ts = _
        rw [findPiece_sound _ _ _ h]
        rfl
      · rfl

def scan (book : List Key) : List Token → List Piece
  | [] => []
  | t :: ts => (next book t ts).1 :: scan book (ts.drop (next book t ts).2)
termination_by ts => ts.length
decreasing_by simp; omega

theorem scan_exact (book : List Key) (ts : List Token) :
    (scan book ts).flatMap spelling = decode ts := by
  induction ts using scan.induct book with
  | case1 => rw [scan]; rfl
  | case2 t ts ih => rw [scan, List.flatMap_cons, ih, next_sound]

def pieces (s : String) := scan dictionary (tokenize .latex s.toList)
def core (s : String) := keys (pieces s)
def compress (s : String) := (core s, rank (pieces s))

def restore (ks : List Key) (n : Nat) : Option String :=
  if n < capacity ks then some (String.ofList ((unrank ks n).flatMap spelling)) else none

theorem exact_source (s : String) : restore (compress s).1 (compress s).2 = some s := by
  change restore (keys (pieces s)) (rank (pieces s)) = _
  rw [restore, ite_eq_left (rank_lt _), unrank_rank, pieces, scan_exact, decode_tokenize,
    String.ofList_toList]

theorem unsafe_without_metadata (s t : String) (h : core s = core t) (hne : s ≠ t) :
    (compress s).2 ≠ (compress t).2 := by
  intro e
  have he : compress s = compress t := Prod.ext h e
  have hs := exact_source s
  rw [he, exact_source] at hs
  exact hne (Option.some.inj hs.symm)

def verify (s : String) (heads : List String) (n count : Nat) : Bool :=
  let ps := pieces s
  let ks := keys ps
  decide (heads = ks.map (fun k => String.ofList k.head) ∧ n = rank ps ∧ count = capacity ks)

theorem verify_sound (s : String) (heads : List String) (n count : Nat)
    (h : verify s heads n count = true) :
    n < count ∧ restore (core s) n = some s ∧ heads = (core s).map (fun k => String.ofList k.head) := by
  obtain ⟨hh, he, hc⟩ := of_decide_eq_true h
  rw [he, hc]
  exact ⟨rank_lt _, exact_source _, hh⟩

/-- A v1 wire key names its menu by the first spelling. Unknown labels
carry a one-element menu. Keep boundaries explicit even for literal text. -/
def keyOf (label : String) : Key :=
  (dictionary.find? (fun k => k.head == label.toList)).getD ⟨label.toList, []⟩

def inflate (heads : List String) (n : Nat) := restore (heads.map keyOf) n

def checkPacket (s : String) (heads : List String) (n count : Nat) : Bool :=
  verify s heads n count && decide (inflate heads n = some s)

theorem checkPacket_sound (s : String) (heads : List String) (n count : Nat)
    (h : checkPacket s heads n count = true) :
    inflate heads n = some s ∧ n < count ∧ heads = (core s).map (fun k => String.ofList k.head) := by
  obtain ⟨hv, hi⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlt, _, he⟩ := verify_sound _ _ _ _ hv
  exact ⟨of_decide_eq_true hi, hlt, he⟩

end TokenLib.MathCompression
