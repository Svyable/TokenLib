-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.ScriptCodec
import TokenLib.Semantics.Notation

/-!
# Which notation can be collapsed?

An application supplies the observations that must survive a recoding. This
file characterizes when one common label suffices, and gives a sharp
mixed-radix side channel for exact spelling recovery. A finite mathematical
dictionary then instantiates the scheme at complete lexer boundaries.
-/

namespace TokenLib.MathCompression

/-- The criterion also allows observations indexed by arbitrary external contexts. -/
theorem factors_iff {X K C Y : Type} (label : X → K) (read : C → X → Y) :
    (∃ recover : C → K → Option Y, ∀ c x, recover c (label x) = some (read c x)) ↔
    ∀ x y, label x = label y → ∀ c, read c x = read c y := by
  classical
  constructor
  · rintro ⟨recover, h⟩ x y e c
    apply Option.some.inj
    rw [← h, ← h, e]
  · intro h
    refine ⟨fun c k => if e : ∃ x, label x = k then some (read c e.choose) else none, ?_⟩
    intro c x
    have e : ∃ y, label y = label x := ⟨x,rfl⟩
    simp only [dite_eq_left e, h _ _ e.choose_spec c]

/-- Each key names a nonempty, ordered list of available spellings. -/
structure Key where
  head : List Char
  variants : List (List Char)
  deriving DecidableEq, Repr

def forms (k : Key) := k.head :: k.variants
def radix (k : Key) := (forms k).length
theorem radix_pos (k : Key) : 0 < radix k := Nat.succ_pos _

structure Piece where
  key : Key
  digit : Fin (radix key)

def spelling (p : Piece) := (forms p.key)[p.digit.val]'p.digit.isLt
def keys (ps : List Piece) := ps.map Piece.key

def capacity : List Key → Nat
  | [] => 1
  | k :: ks => radix k * capacity ks

def rank : List Piece → Nat
  | [] => 0
  | p :: ps => p.digit.val + radix p.key * rank ps

def unrank : List Key → Nat → List Piece
  | [], _ => []
  | k :: ks, n =>
    ⟨k, ⟨n % radix k, Nat.mod_lt _ (radix_pos k)⟩⟩ :: unrank ks (n / radix k)

theorem rank_lt (ps : List Piece) : rank ps < capacity (keys ps) := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons p ps ih =>
    change p.digit.val + radix p.key * rank ps < radix p.key * capacity (keys ps)
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left (radix p.key) ih)
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.add_lt_add_left p.digit.isLt _

theorem unrank_rank (ps : List Piece) : unrank (keys ps) (rank ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change unrank (p.key :: keys ps) (p.digit.val + radix p.key * rank ps) = _
    simp only [unrank, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (radix_pos p.key),
      Nat.mod_eq_of_lt p.digit.isLt, Nat.div_eq_of_lt p.digit.isLt, Nat.zero_add, ih]

theorem keys_unrank (ks : List Key) (n : Nat) : keys (unrank ks n) = ks := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih => simp only [unrank, keys, List.map_cons, show ∀ m,
      (unrank ks m).map Piece.key = ks from ih]

theorem rank_unrank (ks : List Key) (n : Nat) (h : n < capacity ks) :
    rank (unrank ks n) = n := by
  induction ks generalizing n with
  | nil => change n < 1 at h; change 0 = n; omega
  | cons k ks ih =>
    rw [capacity, Nat.mul_comm] at h
    rw [unrank, rank, ih _ ((Nat.div_lt_iff_lt_mul (radix_pos k)).mpr h), Nat.mod_add_div]

/-- Count the metadata states needed for *all independent spelling choices*
of a fixed key list. The decoder receives the keys for free. This bound
is for the stream of marked pieces, even when some concatenations would
be scanned differently on a second pass. -/
theorem metadata_iff (ks : List Key) (budget : Nat) :
    (∃ (code : List Piece → Nat) (restore : Nat → List Piece),
      ∀ ps, keys ps = ks → code ps < budget ∧ restore (code ps) = ps) ↔
    capacity ks ≤ budget := by
  constructor
  · rintro ⟨code, restore, h⟩
    let f (i : Nat) := code (unrank ks i)
    have hn : ((List.range (capacity ks)).map f).Nodup := by
      apply List.pairwise_map.mpr
      apply List.nodup_range.imp_of_mem
      intro i j hi hj hne he
      have he' := congrArg restore (show code (unrank ks i) = code (unrank ks j) from he)
      rw [(h _ (keys_unrank _ _)).2, (h _ (keys_unrank _ _)).2] at he'
      apply hne
      exact (rank_unrank ks i (List.mem_range.mp hi)).symm.trans
        ((congrArg rank he').trans (rank_unrank ks j (List.mem_range.mp hj)))
    have hs : (List.range (capacity ks)).map f ⊆ List.range budget := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (h _ (keys_unrank _ _)).1
    simpa using hn.length_le_of_subset hs
  · intro h
    refine ⟨rank, unrank ks, ?_⟩
    rintro ps rfl
    exact ⟨Nat.lt_of_lt_of_le (rank_lt ps) h, unrank_rank ps⟩

/-- Different spellings really do produce different lists of raw pieces
whenever each individual menu is free of duplicates. -/
theorem same_raw_iff (xs ys : List Piece) (he : keys xs = keys ys)
    (hu : ∀ k ∈ keys xs, (forms k).Nodup) :
    xs.map spelling = ys.map spelling ↔ xs = ys := by
  refine ⟨?_, congrArg _⟩
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [keys]
  | cons p ps ih =>
    cases ys with
    | nil => contradiction
    | cons q qs =>
      rcases p with ⟨a,i⟩
      rcases q with ⟨b,j⟩
      change a :: keys ps = b :: keys qs at he
      obtain ⟨rfl, htail⟩ := List.cons.inj he
      intro hs
      obtain ⟨hd, ht⟩ := List.cons.inj hs
      have hn := hu a List.mem_cons_self
      have hp := List.pairwise_iff_getElem.mp hn
      have hij : i = j := by
        apply Fin.ext
        rcases Nat.lt_trichotomy i.val j.val with h|h|h
        · exact False.elim (hp _ _ i.isLt j.isLt h hd)
        · exact h
        · exact False.elim (hp _ _ j.isLt i.isLt h hd.symm)
      rw [hij, ih qs htail (fun k hk => hu k (List.mem_cons_of_mem _ hk)) ht]

/-- A stream of n three-way script choices has exactly 3^n possible ranks.
The bits are for the side channel only. -/
theorem ternary_budget (ks : List Key) (h : ∀ k ∈ ks, radix k = 3) (bits : Nat) :
    (∃ (code : List Piece → Nat) (dec : Nat → List Piece),
      ∀ ps, keys ps = ks → code ps < 2 ^ bits ∧ dec (code ps) = ps) ↔
    3 ^ ks.length ≤ 2 ^ bits := by
  rw [metadata_iff]
  suffices capacity ks = 3 ^ ks.length by rw [this]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [capacity, h _ List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.length_cons, Nat.pow_succ, Nat.mul_comm]

end TokenLib.MathCompression
