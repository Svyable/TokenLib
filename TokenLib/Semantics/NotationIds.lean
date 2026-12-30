-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.NotationTrace

/-!
# TokenLib numeric notation vocabulary v1

Valid Unicode scalars keep their numbers. Above the scalar range, one ID
represents a whole control word. Only lexical boundaries can start a match.
All other spellings fall back to their scalar sequence, including unknown
commands, comments, spaces and malformed input. Scanning and decoding need
no Unicode normalization and make no claim about a model's own vocabulary.

The book is frozen in version 1. It records ASCII control words observed in
the Geek to Me snapshot (see docs/geek-LICENSE.txt). The round trip proof
works for *any* ordered book, even one with duplicate entries.
-/

namespace TokenLib.Notation

def names := "Bumpeq Cap Cup Delta Downarrow Gamma Lambda Leftarrow Leftrightarrow Longrightarrow Omega Phi Rightarrow Subset Supset Uparrow Vdash Vert Vvdash aleph alpha amalg angle approx approxeq ast asymp backsimeq bar barvee barwedge because begin beta beth bigcap bigcup bigoplus bigotimes bigvee bigwedge binom blacksquare bmod boldsymbol bot bowtie boxdot boxed boxminus boxplus boxtimes bullet bumpeq cap cdot cdots chi circ circeq circledast circledcirc circleddash coloneqq complement cong coprod cup curlyeqprec curlyeqsucc curlyvee curlywedge dagger daleth dashv ddots delta diamond displaystyle div divideontimes dot doteq doteqdot dotminus dotplus downarrow ell emptyset end epsilon eqcirc eqqcolon eqsim eqslantgtr eqslantless equiv eta exists fallingdotseq forall frac frown gamma gcd geq geqq gg ggg gimel gneqq gnsim gtrdot gtreqless gtrless gtrsim hat hbar iddots iff iiint iint in infty int iota kappa ker lambda land langle lceil left leftarrow leftrightarrow leq leqq lessdot lesseqgtr lessgtr lesssim lfloor lhd lim ll llbracket lll ln lneqq lnsim log longleftarrow longrightarrow lor ltimes mapsto mathbb mathbf mathbin mathcal mathfrak mathrel mathrm max measuredangle mid min models mp mu multimap nVDash nVdash nabla napprox ncong ne nearrow neg neq nexists ngeq ngtr ngtrsim ni nleq nless nlesssim nmid not notin nparallel nprec npreceq nsim nsimeq nsqsubseteq nsqsupseteq nsubseteq nsucc nsucceq nsupseteq ntriangleleft ntrianglelefteq ntriangleright ntrianglerighteq nu nvDash nvdash nwarrow odot oiiint oiint oint omega ominus operatorname oplus oslash otimes overline parallel partial perp phi pi pitchfork pm prec preceq precnsim precsim prod propto psi quad rangle rceil rfloor rhd rho right rightarrow rightarrowtail risingdotseq rrbracket rtimes searrow setminus sigma sim simeq smile sphericalangle sqcap sqcup sqrt sqsubset sqsubseteq sqsupset sqsupseteq square star subset subseteq subsetneq succ succeq succnsim succsim sum supset supseteq supsetneq swarrow tau tfrac therefore theta times to top triangle triangleq twoheadrightarrow underline unlhd unrhd uparrow upharpoonright uplus upsilon varepsilon varphi varpi varrho varsigma vartheta vdash vdots vee veebar wedge wp wr xi zeta"

abbrev Book := List (List Char)

def book : Book := (names.splitOn " ").map fun s => '\\' :: s.toList

def firstCommand : Nat := 0x110000

def pieceIds (v : Book) (t : Token) : List Nat :=
  if t.kind = .controlWord ∧ t.spelling ∈ v then [firstCommand + v.idxOf t.spelling]
  else t.spelling.map Char.toNat

def encodeIds (v : Book) (m : Mode) (xs : List Char) : List Nat :=
  (tokenize m xs).flatMap (pieceIds v)

def readId (v : Book) (n : Nat) : Option (List Char) :=
  if n < firstCommand then
    if n.isValidChar then some [Char.ofNat n] else none
  else v[n - firstCommand]?

def decodeIds (v : Book) : List Nat → Option (List Char)
  | [] => some []
  | i :: is => do
    let xs ← readId v i
    let ys ← decodeIds v is
    return xs ++ ys

theorem scalar_id (v : Book) (c : Char) : readId v c.toNat = some [c] := by
  have h : c.toNat.isValidChar := c.valid
  have hn : c.toNat < firstCommand := by unfold firstCommand; unfold Nat.isValidChar at h; omega
  simp [readId, hn, h]

theorem command_id (v : Book) {cs : List Char} (h : cs ∈ v) :
    readId v (firstCommand + v.idxOf cs) = some cs := by
  have hi := List.idxOf_lt_length_iff.mpr h
  rw [readId, ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi,
    List.getElem_idxOf hi]

theorem fallback_append (v : Book) (cs : List Char) (is : List Nat) (ys : List Char)
    (h : decodeIds v is = some ys) :
    decodeIds v (cs.map Char.toNat ++ is) = some (cs ++ ys) := by
  induction cs with
  | nil => exact h
  | cons c cs ih => simp [decodeIds, scalar_id, ih]

theorem expand_tokens (v : Book) (ts : List Token) :
    decodeIds v (ts.flatMap (pieceIds v)) = some (decode ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, pieceIds, decode, List.flatMap_cons, ← decode]
    split
    · rename_i h
      simp only [List.cons_append, List.nil_append, decodeIds, command_id v h.2, ih]
      rfl
    · exact fallback_append v _ _ _ ih

theorem ids_roundtrip (v : Book) (m : Mode) (xs : List Char) :
    decodeIds v (encodeIds v m xs) = some xs := by
  rw [encodeIds, expand_tokens, decode_tokenize]

theorem ids_injective (v : Book) (m : Mode) (xs ys : List Char) :
    encodeIds v m xs = encodeIds v m ys ↔ xs = ys := by
  constructor
  · intro h
    simpa only [ids_roundtrip, Option.some.injEq] using congrArg (decodeIds v) h
  · exact congrArg _

/-- A decodable stream may still spell out a known command as raw letters.
Require the canonical IDs and an exact trace in the claimed mode. -/
def verifyIds (v : Book) (m : Mode) (xs : List Char) (rs : List Row) (ids : List Nat) : Bool :=
  verify m xs rs && decide (ids = rs.flatMap fun r => pieceIds v r.token)

theorem verifyIds_iff (v : Book) (m : Mode) (xs : List Char) (rs : List Row) (ids : List Nat) :
    verifyIds v m xs rs ids = true ↔ rs = trace m xs ∧ ids = encodeIds v m xs := by
  rw [verifyIds, Bool.and_eq_true, verify_iff, decide_eq_true_eq]
  by_cases h : rs = trace m xs
  · have he : (trace m xs).flatMap (fun r => pieceIds v r.token) = encodeIds v m xs := by
      rw [encodeIds, ← project {} 0 0 (tokenize m xs), List.flatMap_map]
      rfl
    rw [h, he]
  · simp [h]

theorem verified_ids (v : Book) (m : Mode) (s : String) (rs : List Row) (ids : List Nat)
    (h : verifyIds v m s.toList rs ids = true) :
    decodeIds v ids = some s.toList ∧ Covers rs 0 0 s.toList.length s.utf8ByteSize := by
  obtain ⟨hr, hi⟩ := (verifyIds_iff _ _ _ _ _).mp h
  rw [hi, ids_roundtrip]
  exact ⟨rfl, (verified_coverage _ _ _ ((verify_iff _ _ _).mpr hr)).2⟩

end TokenLib.Notation
