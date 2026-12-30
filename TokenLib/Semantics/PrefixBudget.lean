-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Trilock

/-!
# Exact prefix budgets and lossless pruning

Offsets and whole-prefix costs are supplied. The caller chooses the unit and
the admissible boundaries. No segmentation algorithm or tokenizer is assumed.
The scan uses zero as its fallback. The empty cut is an attained answer when
listed and affordable. Every positive answer is attained unconditionally.

A positive offset is indispensable exactly when it wins at its own cost.
This certifies all budgets at once, even when extension decreases cost.
Repeated copies of a winning offset carry no additional information.
-/

namespace TokenLib.PrefixBudget

/-- Scan every supplied cut, in any order. -/
def longest (cost : Nat → Nat) (b : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks =>
    let best := longest cost b ks
    if cost k ≤ b ∧ best ≤ k then k else best

theorem longest_le_iff (cost : Nat → Nat) (b : Nat) (xs : List Nat) (q : Nat) :
    longest cost b xs ≤ q ↔ ∀ k ∈ xs, cost k ≤ b → k ≤ q := by
  induction xs with
  | nil => simp [longest]
  | cons k ks ih =>
    simp only [longest, List.forall_mem_cons, ← ih]
    split
    · rename_i hk
      exact ⟨fun h => ⟨fun _ => h, Nat.le_trans hk.2 h⟩, fun h => h.1 hk.1⟩
    · rename_i hk
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      intro ha
      have hlt : ¬ longest cost b ks ≤ k := fun ht => hk ⟨ha, ht⟩
      omega

theorem candidate_le {cost : Nat → Nat} {b k : Nat} {xs : List Nat}
    (hm : k ∈ xs) (ha : cost k ≤ b) : k ≤ longest cost b xs :=
  (longest_le_iff cost b xs _).mp (Nat.le_refl _) k hm ha

theorem positive_attained (cost : Nat → Nat) (b : Nat) (xs : List Nat)
    (hp : 0 < longest cost b xs) :
    longest cost b xs ∈ xs ∧ cost (longest cost b xs) ≤ b := by
  induction xs with
  | nil => simp [longest] at hp
  | cons k ks ih =>
    simp only [longest] at hp ⊢
    by_cases h : cost k ≤ b ∧ longest cost b ks ≤ k
    · rw [ite_eq_left h]
      exact ⟨List.mem_cons_self, h.1⟩
    · rw [ite_eq_right h] at hp ⊢
      exact ⟨List.mem_cons_of_mem k (ih hp).1, (ih hp).2⟩

/-- The answer belongs to the allowed cuts and respects the budget. -/
theorem longest_attained (cost : Nat → Nat) (b : Nat) (xs : List Nat)
    (hmem : 0 ∈ xs) (hfree : cost 0 ≤ b) :
    longest cost b xs ∈ xs ∧ cost (longest cost b xs) ≤ b := by
  by_cases hp : 0 < longest cost b xs
  · exact positive_attained cost b xs hp
  · rw [Nat.eq_zero_of_not_pos hp]
    exact ⟨hmem, hfree⟩

/-- Only the budget needs to increase. Costs need not be monotone in length. -/
theorem longest_mono (cost : Nat → Nat) (xs : List Nat) {a b : Nat}
    (hab : a ≤ b) : longest cost a xs ≤ longest cost b xs := by
  apply (longest_le_iff cost a xs _).mpr
  exact fun _ hm ha => candidate_le hm (Nat.le_trans ha hab)

/-- Independent shards combine by maximum. Both use the same global offsets. -/
theorem longest_append (cost : Nat → Nat) (b : Nat) (xs ys : List Nat) :
    longest cost b (xs ++ ys) = max (longest cost b xs) (longest cost b ys) := by
  have eq : ∀ q, longest cost b (xs ++ ys) ≤ q ↔
      max (longest cost b xs) (longest cost b ys) ≤ q := by
    intro q
    simp only [Nat.max_le, longest_le_iff, List.forall_mem_append]
  exact Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))

/-- Keep the positive offsets that win at their own affordability thresholds.
This direct implementation makes one scan per candidate. -/
def frontier (cost : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.filter fun k => decide (0 < k ∧ longest cost (cost k) xs = k)

theorem mem_frontier_iff (cost : Nat → Nat) (xs : List Nat) (k : Nat) :
    k ∈ frontier cost xs ↔ k ∈ xs ∧ 0 < k ∧ longest cost (cost k) xs = k := by
  simp [frontier]

/-- Every positive optimum remains optimal when spend falls to its exact cost. -/
theorem winner_mem_frontier (cost : Nat → Nat) (b : Nat) (xs : List Nat)
    (hp : 0 < longest cost b xs) : longest cost b xs ∈ frontier cost xs := by
  obtain ⟨hm, ha⟩ := positive_attained cost b xs hp
  apply (mem_frontier_iff cost xs _).mpr
  exact ⟨hm, hp, Nat.le_antisymm (longest_mono cost xs ha)
    (candidate_le hm (Nat.le_refl _))⟩

/-- A subtable answers every budget exactly iff it contains every winning
positive offset. The empty fallback does not need a stored row. -/
theorem lossless_iff (cost : Nat → Nat) (xs ys : List Nat)
    (hsub : ∀ k ∈ ys, k ∈ xs) :
    (∀ b, longest cost b xs = longest cost b ys) ↔
      ∀ k ∈ frontier cost xs, k ∈ ys := by
  constructor
  · intro h k hk
    obtain ⟨_, hp, he⟩ := (mem_frontier_iff cost xs k).mp hk
    rw [h (cost k)] at he
    have hpos : 0 < longest cost (cost k) ys := by rw [he]; exact hp
    have hm := (positive_attained cost (cost k) ys hpos).1
    rw [he] at hm
    exact hm
  · intro hf b
    apply Nat.le_antisymm
    · by_cases hp : 0 < longest cost b xs
      · exact candidate_le (hf _ (winner_mem_frontier cost b xs hp))
          (positive_attained cost b xs hp).2
      · rw [Nat.eq_zero_of_not_pos hp]
        exact Nat.zero_le _
    · apply (longest_le_iff cost b ys _).mpr
      exact fun k hm ha => candidate_le (hsub k hm) ha

theorem longest_frontier (cost : Nat → Nat) (b : Nat) (xs : List Nat) :
    longest cost b (frontier cost xs) = longest cost b xs := by
  have sub : ∀ k ∈ frontier cost xs, k ∈ xs :=
    fun k hk => ((mem_frontier_iff cost xs k).mp hk).1
  exact ((lossless_iff cost xs _ sub).mpr (fun _ hk => hk) b).symm

theorem longest_compressed_append (cost : Nat → Nat) (b : Nat) (xs ys : List Nat) :
    longest cost b (frontier cost xs ++ frontier cost ys) =
      longest cost b (xs ++ ys) := by
  rw [longest_append, longest_frontier, longest_frontier, longest_append]

/-- A proposed compression must only keep supplied cuts. -/
structure Compression where
  cost : Nat → Nat
  cuts : List Nat
  kept : List Nat
  sub : ∀ k ∈ kept, k ∈ cuts

/-- Finite Boolean verification of an unbounded family of budget queries. -/
def losslessToken : SemanticToken Compression where
  key := "LOSSLESS_PREFIX_BUDGET"
  meaning := fun t => ∀ b, longest t.cost b t.cuts = longest t.cost b t.kept
  check := fun t => (frontier t.cost t.cuts).all fun k => decide (k ∈ t.kept)
  correct := by
    intro t
    rw [lossless_iff t.cost t.cuts t.kept t.sub]
    simp

end TokenLib.PrefixBudget
