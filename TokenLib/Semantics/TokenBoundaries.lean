-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.PrefixBudget

/-!
# Whole-token truncation at shared byte boundaries

Each stream is an ordered list of decoded token byte pieces and a token budget.
A token may end inside a UTF-8 scalar. Only concatenated bytes are compared.
The caller supplies the grapheme pieces. Correct segmentation and the origin of
the token pieces are separate obligations. No prefix is re-encoded here.

The checked optimizer requires identical source bytes across all streams.
Its certificate includes the retained bytes and the discarded suffix, even for
empty pieces, oversized budgets, or several tokenizers with different cuts.
-/

namespace TokenLib.TokenBoundaries

abbrev Pieces := List (List UInt8)

structure Stream where
  pieces : Pieces
  budget : Nat

/-- Byte offset after retaining up to the first i pieces. -/
def offset (p : Pieces) (i : Nat) : Nat := (p.take i).flatten.length

theorem split_bytes (p : Pieces) (i : Nat) :
    p.flatten = (p.take i).flatten ++ (p.drop i).flatten := by
  rw [← List.flatten_append, List.take_append_drop]

theorem offset_mono (p : Pieces) {i j : Nat} (h : i ≤ j) :
    offset p i ≤ offset p j := by
  have ht := List.take_prefix i (p.take j)
  rw [List.take_take, Nat.min_eq_left h] at ht
  obtain ⟨rest, hr⟩ := ht
  unfold offset
  rw [← hr, List.flatten_append, List.length_append]
  omega

def SameSplit (p q : Pieces) (i j : Nat) : Prop :=
  (p.take i).flatten = (q.take j).flatten ∧ (p.drop i).flatten = (q.drop j).flatten

/-- Equal offsets alone cannot certify a split of different source bytes. -/
theorem sameSplit_iff (p q : Pieces) (i j : Nat) :
    SameSplit p q i j ↔ p.flatten = q.flatten ∧ offset p i = offset q j := by
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨?_, congrArg List.length hp⟩
    rw [split_bytes p i, split_bytes q j, hp, hs]
  · rintro ⟨h, he⟩
    have pre (r : Pieces) (n : Nat) :
        r.flatten.take (offset r n) = (r.take n).flatten := by
      rw [split_bytes r n, offset, List.take_left]
    have post (r : Pieces) (n : Nat) :
        r.flatten.drop (offset r n) = (r.drop n).flatten := by
      rw [split_bytes r n, offset, List.drop_left]
    unfold SameSplit
    rw [← pre p i, ← pre q j, ← post p i, ← post q j, h, he]
    exact ⟨rfl, rfl⟩

def cuts (p : Pieces) : List Nat :=
  (List.range (p.length + 1)).map (offset p)

theorem mem_cuts (p : Pieces) (k : Nat) :
    k ∈ cuts p ↔ ∃ i, i ≤ p.length ∧ offset p i = k := by
  simp [cuts, Nat.lt_succ_iff]

theorem zero_mem_cuts (p : Pieces) : 0 ∈ cuts p :=
  (mem_cuts p 0).mpr ⟨0, Nat.zero_le _, rfl⟩

def reachable (e : Stream) : List Nat := cuts (e.pieces.take e.budget)

theorem mem_reachable (e : Stream) (k : Nat) :
    k ∈ reachable e ↔
      ∃ i, i ≤ e.budget ∧ i ≤ e.pieces.length ∧ offset e.pieces i = k := by
  rw [reachable, mem_cuts, List.length_take]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨hb, hl⟩ := Nat.le_min.mp hi
    rw [offset, List.take_take, Nat.min_eq_left hb] at he
    exact ⟨i, hb, hl, he⟩
  · rintro ⟨i, hb, hl, he⟩
    refine ⟨i, Nat.le_min.mpr ⟨hb, hl⟩, ?_⟩
    rw [offset, List.take_take, Nat.min_eq_left hb]
    exact he

/-- Intersect allowed offsets with each budgeted set before maximizing. -/
def common (allowed : List Nat) (streams : List Stream) : List Nat :=
  allowed.filter fun k => streams.all fun e => decide (k ∈ reachable e)

theorem mem_common (allowed : List Nat) (streams : List Stream) (k : Nat) :
    k ∈ common allowed streams ↔ k ∈ allowed ∧ ∀ e ∈ streams, k ∈ reachable e := by
  simp [common]

/-- All token budgets were enforced by the intersection. -/
def best (allowed : List Nat) (streams : List Stream) : Nat :=
  PrefixBudget.longest (fun _ => 0) 0 (common allowed streams)

theorem best_spec {allowed : List Nat} (h : 0 ∈ allowed) (streams : List Stream) :
    best allowed streams ∈ common allowed streams ∧
      ∀ k ∈ common allowed streams, k ≤ best allowed streams := by
  have hz := (mem_common allowed streams 0).mpr ⟨h, fun _ _ => zero_mem_cuts _⟩
  exact ⟨(PrefixBudget.longest_attained (fun _ => 0) 0 _ hz (Nat.le_refl _)).1,
    fun _ hk => PrefixBudget.candidate_le hk (Nat.le_refl _)⟩

/-- For one encoding, naive budget slicing is optimal exactly when its endpoint
is allowed. This includes budgets larger than the stream. -/
theorem naive_iff {allowed : List Nat} (h : 0 ∈ allowed) (p : Pieces) (b : Nat) :
    best allowed [⟨p, b⟩] = offset p b ↔ offset p b ∈ allowed := by
  obtain ⟨hm, hu⟩ := best_spec h [⟨p, b⟩]
  obtain ⟨ha, hr⟩ := (mem_common _ _ _).mp hm
  constructor
  · intro he
    rw [← he]
    exact ha
  · intro he
    obtain ⟨i, hi, _, hi'⟩ := (mem_reachable _ _).mp (hr _ List.mem_cons_self)
    apply Nat.le_antisymm
    · rw [← hi']
      exact offset_mono p hi
    · apply hu
      apply (mem_common _ _ _).mpr
      refine ⟨he, ?_⟩
      intro e hd
      have : e = ⟨p, b⟩ := List.mem_singleton.mp hd
      subst e
      apply (mem_cuts (p.take b) _).mpr
      exact ⟨_, Nat.le_refl _, by rw [offset, List.take_length]; rfl⟩

theorem naive_all_budgets_iff {allowed : List Nat} (h : 0 ∈ allowed) (p : Pieces) :
    (∀ b, best allowed [⟨p, b⟩] = offset p b) ↔ ∀ k ∈ cuts p, k ∈ allowed := by
  constructor
  · intro hall k hk
    obtain ⟨i, _, rfl⟩ := (mem_cuts p k).mp hk
    exact (naive_iff h p i).mp (hall i)
  · intro hall b
    apply (naive_iff h p b).mpr
    apply hall
    apply (mem_cuts _ _).mpr
    by_cases hb : b ≤ p.length
    · exact ⟨b, hb, rfl⟩
    · exact ⟨_, Nat.le_refl _, by
        unfold offset
        rw [List.take_length, List.take_of_length_le (by omega)]⟩

/-- Every encoder has a whole-token split agreeing with the same grapheme split. -/
def Witness (g : Pieces) (streams : List Stream) (k : Nat) : Prop :=
  ∃ j, j ≤ g.length ∧ offset g j = k ∧
    ∀ e ∈ streams, ∃ i, i ≤ e.budget ∧ i ≤ e.pieces.length ∧ SameSplit e.pieces g i j

theorem witness_iff (g : Pieces) (streams : List Stream) (k : Nat) :
    Witness g streams k ↔
      (∀ e ∈ streams, e.pieces.flatten = g.flatten) ∧ k ∈ common (cuts g) streams := by
  rw [mem_common, mem_cuts]
  constructor
  · rintro ⟨j, hj, rfl, hs⟩
    refine ⟨?_, ⟨j, hj, rfl⟩, ?_⟩
    · intro e he
      obtain ⟨i, _, _, hi⟩ := hs e he
      exact ((sameSplit_iff _ _ _ _).mp hi).1
    · intro e he
      obtain ⟨i, hb, hl, hi⟩ := hs e he
      exact (mem_reachable _ _).mpr ⟨i, hb, hl, ((sameSplit_iff _ _ _ _).mp hi).2⟩
  · rintro ⟨hsrc, ⟨j, hj, rfl⟩, hr⟩
    refine ⟨j, hj, rfl, ?_⟩
    intro e he
    obtain ⟨i, hb, hl, hi⟩ := (mem_reachable _ _).mp (hr e he)
    exact ⟨i, hb, hl, (sameSplit_iff _ _ _ _).mpr ⟨hsrc e he, hi⟩⟩

/-- Source mismatch returns none. A legitimate empty prefix returns some zero. -/
def checkedBest (g : Pieces) (streams : List Stream) : Option Nat :=
  if streams.all (fun e => decide (e.pieces.flatten = g.flatten)) then
    some (best (cuts g) streams)
  else none

theorem checkedBest_iff (g : Pieces) (streams : List Stream) (k : Nat) :
    checkedBest g streams = some k ↔
      Witness g streams k ∧ ∀ l, Witness g streams l → l ≤ k := by
  obtain ⟨hm, hu⟩ := best_spec (zero_mem_cuts g) streams
  simp only [checkedBest, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro he
    split at he
    · rename_i h
      cases he
      exact ⟨(witness_iff _ _ _).mpr ⟨h, hm⟩,
        fun l hl => hu l ((witness_iff _ _ _).mp hl).2⟩
    · contradiction
  · rintro ⟨hk, hall⟩
    obtain ⟨h, hm'⟩ := (witness_iff _ _ _).mp hk
    rw [ite_eq_left h]
    exact congrArg some (Nat.le_antisymm (hall _ ((witness_iff _ _ _).mpr ⟨h, hm⟩)) (hu _ hm'))

end TokenLib.TokenBoundaries
