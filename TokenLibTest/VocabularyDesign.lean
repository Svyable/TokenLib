-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.VocabularyDesign

/-! # Unrestricted optimum, greedy obstruction and boundary controls -/

namespace TokenLibTest.VocabularyDesign

open TokenLib.VocabularyDesign
open TokenLib.TokenExtension

def corpus : List (List Char) := ["aaaa".toList, "aaab".toList, "aaba".toList, "abaa".toList]
def aa : Phrase Char := ('a', ['a'])
def aaa : Phrase Char := ('a', ['a', 'a'])
def aba : Phrase Char := ('a', ['b', 'a'])

theorem pool_order :
    pool corpus = [aa, aaa, ('a', ['a','a','a']), ('a', ['a','a','b']),
      ('a', ['a','b']), ('a', ['b']), ('a', ['a','b','a']), aba,
      ('b', ['a']), ('a', ['b','a','a']), ('b', ['a','a'])] := by decide +kernel

/-- The best single addition is uniquely aa. Every possible second addition
to it leaves at least nine symbols. A phrase outside the pool cannot help. -/
theorem greedy_trap :
    invent corpus 1 = [aa] ∧
    (pool corpus).map (fun p => cost corpus [p]) = [11,12,13,13,12,13,13,12,14,13,14] ∧
    (pool corpus).map (fun p => cost corpus [aa,p]) = [11,10,10,9,9,9,9,9,10,9,10] := by
  decide +kernel

/-- The obstruction is global. Even a second phrase of unrestricted length
cannot rescue the best one-slot dictionary. -/
theorem no_second_phrase (p : Phrase Char) : 9 ≤ cost corpus [aa,p] := by
  by_cases hp : p ∈ pool corpus
  · have h : ((pool corpus).map (fun q => cost corpus [aa,q])).all
        (fun n => decide (9 ≤ n)) = true := by
      rw [greedy_trap.2.2]
      decide
    exact of_decide_eq_true ((List.all_eq_true.mp h) _ (List.mem_map_of_mem hp))
  · have hc : cost corpus [aa] ≤ cost corpus [aa,p] := by
      apply cost_le_of_cover
      intro q hq ho
      rcases List.mem_cons.mp hq with he | he
      · exact List.mem_singleton.mpr he
      · exact (hp ((List.mem_singleton.mp he) ▸ ho)).elim
    exact Nat.le_trans (by decide +kernel : 9 ≤ cost corpus [aa]) hc

theorem unique_first (p : Phrase Char) (h : cost corpus [p] ≤ 11) : p = aa := by
  by_cases hp : p ∈ pool corpus
  · have hall : (pool corpus).all (fun q => decide (cost corpus [q] ≤ 11 → q = aa)) = true := by
      decide +kernel
    exact (of_decide_eq_true ((List.all_eq_true.mp hall) p hp)) h
  · have hc : cost corpus [] ≤ cost corpus [p] := by
      apply cost_le_of_cover
      intro q hq ho
      exact (hp ((List.mem_singleton.mp hq) ▸ ho)).elim
    exact ((by decide +kernel : ¬ cost corpus [] ≤ 11) (Nat.le_trans hc h)).elim

theorem exact_pair :
    invent corpus 2 = [aaa, aba] ∧ cost corpus [aaa, aba] = 8 := by
  decide +kernel

/-- No choice of two new IDs of any lengths, using any allowed parsing,
can encode this corpus in seven symbols. Eight is feasible. -/
theorem sharp_eight (budget : Nat) :
    (∃ (γ : Type) (book : Book Char γ) (ids : List γ) (ys : List (List (Char ⊕ γ))),
      ids.length ≤ 2 ∧ (∀ zs ∈ ys, Allowed ids zs) ∧ ys.map (expand book) = corpus ∧
      (ys.map List.length).sum ≤ budget) ↔ 8 ≤ budget := by
  rw [attainable_iff, exact_pair.1, exact_pair.2]

/-- Keeping an optimal first addition can have arbitrarily large additive
regret, even after a globally optimal choice of the second addition. -/
theorem greedy_regret (n : Nat) (hn : 0 < n) (p q : Phrase Char)
    (h : cost (repeatRows n corpus) [p] = cost (repeatRows n corpus) (invent (repeatRows n corpus) 1)) :
    cost (repeatRows n corpus) (invent (repeatRows n corpus) 2) + n ≤
      cost (repeatRows n corpus) [p,q] := by
  have ha : cost corpus [aa] = 11 := by decide +kernel
  rw [repeat_optimum, repeat_cost, greedy_trap.1, ha] at h
  have hp := unique_first p (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hn)
  rw [hp, repeat_optimum, repeat_cost, exact_pair.1, exact_pair.2]
  have := Nat.mul_le_mul_left n (no_second_phrase q)
  omega

/-- No phrase can bridge two rows, even when concatenation would save a slot. -/
theorem separate_rows :
    pool [['x'],['²']] = [] ∧ invent [['x'],['²']] 1 = [] ∧
    invent [['x','²']] 1 = [('x',['²'])] := by
  decide +kernel

/-- A tied score prefers fewer phrases, then the first occurrence.
Scripts retain their position tags in the source sequence. -/
theorem deterministic_ties :
    let sub : Phrase Char := ('x',['₂'])
    let sup : Phrase Char := ('x',['²'])
    let rows := [['x','₂','x','²']]
    choose rows [sub,sup] 1 = [sub] ∧ choose rows [sup,sub] 1 = [sup] ∧
    choose rows [('z',['x']),('x',[]),sub,sub,sup] 5 = [sub,sup] := by
  decide +kernel

theorem edge_cases :
    invent ([] : List (List Nat)) 82 = [] ∧
    invent corpus 0 = [] ∧ cost corpus [] = 16 ∧
    cost [['a', 'a','a','a','a']] [aa] = 3 := by
  decide +kernel

end TokenLibTest.VocabularyDesign
