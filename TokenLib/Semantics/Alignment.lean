-- SPDX-License-Identifier: 0BSD
import Std

/-!
# Exact finite alignment ambiguity

Inspired by Michael Sharpe / Project 89's symmetry obstruction in
Foundation/Rung0_Substrate/ZeroNNFrontierTheorems.lean, revision
ed27b49b32482ef6e32e59a56f8c2878c891894c (Apache-2.0), in particular
gramAut_subgroup, block_domain_swap_obstruction, and
one_anchor_per_domain_breaks_swap_symmetry. See also the author's CC-BY
paper https://coherence.greenloom.org/papers/the-platonic-manifold/.

This is an independent list-native proof rather than copied donor code.
TokenLib has no Mathlib dependency. A multiplicity-preserving relabeling is
the explicit finite certificate corresponding to translation in a finite
group action. The lemma does not assume or formalize an ambient group API.
The resulting score is an exact count ratio, not floating point probability.
-/

namespace TokenLib.Alignment

variable {H E B : Type}

/-- A relabeling of uniformly enumerated hidden worlds carries one fibre to another. -/
theorem fiber_count_eq_of_relabeling [DecidableEq E]
    (worlds : List H) (entity : H → E) (x y : E)
    (translate : H → H) (hp : (worlds.map translate).Perm worlds)
    (hf : ∀ h ∈ worlds, entity (translate h) = y ↔ entity h = x) :
    worlds.countP (fun h ↦ decide (entity h = x)) =
      worlds.countP (fun h ↦ decide (entity h = y)) := by
  have h := hp.countP_eq (fun h ↦ decide (entity h = y))
  rw [List.countP_map] at h
  calc
    _ = worlds.countP ((fun h ↦ decide (entity h = y)) ∘ translate) := by
      apply List.countP_congr
      intro a ha
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact (hf a ha).symm
    _ = _ := h

/-- Replicate every orbit member with the same hidden-world multiplicity. -/
def replicated (orbit : List E) (m : Nat) : List E :=
  orbit.flatMap (List.replicate m)

/-- Count a predicate on the orbit's equally repeated list. -/
theorem replicated_countP (orbit : List E) (m : Nat) (p : E → Bool) :
    (replicated orbit m).countP p = m * orbit.countP p := by
  induction orbit with
  | nil => simp [replicated]
  | cons a rest ih =>
    simp only [replicated, List.flatMap_cons, List.countP_append, List.countP_replicate,
      List.countP_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    split <;> simp <;> omega

/-- Equal fibres and exhaustive, duplicate-free orbit membership certify the full
hidden-outcome multiset, rather than only a bound on single-entity accuracy. -/
theorem uniform_profile [BEq E] [LawfulBEq E] [DecidableEq E]
    (outcomes orbit : List E) (m : Nat) (hn : orbit.Nodup)
    (hs : ∀ x, x ∈ outcomes ↔ x ∈ orbit)
    (hf : ∀ x ∈ orbit, outcomes.count x = m) :
    outcomes.Perm (replicated orbit m) := by
  rw [List.perm_iff_count]
  intro x
  calc
    outcomes.count x = m * orbit.count x := by
      rw [hn.count]
      by_cases hx : x ∈ orbit
      · simp [hx, hf x hx]
      · have ho : x ∉ outcomes := fun h ↦ hx ((hs x).mp h)
        simp [hx, List.count_eq_zero_of_not_mem ho]
    _ = (replicated orbit m).count x := by
      simp only [List.count_eq_countP, replicated_countP]

/-- Every classifier predicate has the same success fraction on hidden worlds as
on distinct orbit entities: the common multiplicity cancels. -/
theorem score_ratio (outcomes orbit : List E) (m : Nat)
    (hp : outcomes.Perm (replicated orbit m)) (p : E → Bool) :
    outcomes.countP p = m * orbit.countP p ∧ outcomes.length = m * orbit.length := by
  constructor
  · rw [hp.countP_eq p, replicated_countP]
  · rw [hp.length_eq]
    clear hp outcomes
    induction orbit with
    | nil => simp [replicated]
    | cons a rest ih =>
      simp only [replicated, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons] at ih ⊢
      rw [ih, Nat.mul_add, Nat.mul_one]
      omega

/-- A top-k candidate rule selects at most k distinct possible entities. -/
theorem topk_bound (orbit : List E) (p : E → Bool) (k : Nat)
    (hk : orbit.countP p ≤ k) :
    orbit.countP p ≤ min k orbit.length :=
  Nat.le_min.mpr ⟨hk, List.countP_le_length⟩

/-- The first k distinct orbit members attain the sharp numerator min(k, orbit.length). -/
theorem topk_attained [DecidableEq E] (orbit : List E) (hn : orbit.Nodup) (k : Nat) :
    orbit.countP (fun e ↦ decide (e ∈ orbit.take k)) = min k orbit.length := by
  let p : E → Bool := fun e ↦ decide (e ∈ orbit.take k)
  have hs : orbit.take k ++ orbit.drop k = orbit := List.take_append_drop k orbit
  have hn' : (orbit.take k ++ orbit.drop k).Nodup := hs.symm ▸ hn
  have hd := (List.nodup_append.mp hn').2.2
  have ht : (orbit.take k).countP p = (orbit.take k).length := by
    apply List.countP_eq_length.mpr
    intro e he
    simp [p, he]
  have hz : (orbit.drop k).countP p = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he h
    have hp : e ∈ orbit.take k := by simpa [p] using h
    exact hd e hp e he rfl
  change orbit.countP p = _
  calc
    orbit.countP p = (orbit.take k ++ orbit.drop k).countP p :=
      congrArg (List.countP p) hs.symm
    _ = (orbit.take k).length := by rw [List.countP_append, ht, hz, Nat.add_zero]
    _ = _ := List.length_take

/-- Perfect answer classification can hold even when the underlying entity is ambiguous. -/
theorem answer_perfect_iff [DecidableEq B] (orbit : List E) (answer : E → B) (b : B) :
    orbit.countP (fun e ↦ decide (answer e = b)) = orbit.length ↔
      ∀ e ∈ orbit, answer e = b := by
  rw [List.countP_eq_length]
  simp

/-- The exact class score numerator is the count of the corresponding orbit fibre. -/
theorem answer_score [DecidableEq B] (outcomes orbit : List E) (m : Nat)
    (hp : outcomes.Perm (replicated orbit m)) (answer : E → B) (b : B) :
    outcomes.countP (fun e ↦ decide (answer e = b)) =
      m * (orbit.filter (fun e ↦ decide (answer e = b))).length := by
  rw [(score_ratio outcomes orbit m hp _).1, List.countP_eq_length_filter]

/-- Maximum class numerator over a finite list of allowed answers. -/
def bestAnswer [DecidableEq B] (orbit : List E) (answer : E → B) : List B → Nat
  | [] => 0
  | b :: bs =>
    max (orbit.countP (fun e ↦ decide (answer e = b))) (bestAnswer orbit answer bs)

theorem bestAnswer_bound [DecidableEq B] (orbit : List E) (answer : E → B)
    (bs : List B) (b : B) (hb : b ∈ bs) :
    orbit.countP (fun e ↦ decide (answer e = b)) ≤ bestAnswer orbit answer bs := by
  induction bs with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.mem_cons] at hb
    rcases hb with h | h
    · subst b
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem bestAnswer_attained [DecidableEq B] (orbit : List E) (answer : E → B)
    (bs : List B) (hn : bs ≠ []) :
    ∃ b ∈ bs, orbit.countP (fun e ↦ decide (answer e = b)) = bestAnswer orbit answer bs := by
  induction bs with
  | nil => exact (hn rfl).elim
  | cons a as ih =>
    by_cases h : as = []
    · subst as
      exact ⟨a, by simp, by simp [bestAnswer]⟩
    · obtain ⟨b, hb, he⟩ := ih h
      by_cases hc : bestAnswer orbit answer as ≤ orbit.countP (fun e ↦ decide (answer e = a))
      · exact ⟨a, by simp, by simp [bestAnswer, Nat.max_eq_left hc]⟩
      · have hc' := Nat.le_of_lt (Nat.lt_of_not_ge hc)
        exact ⟨b, by simp [hb], by rw [he, bestAnswer, Nat.max_eq_right hc']⟩

/-- Constant semantic answers hide every entity in an arbitrarily large ambiguous block. -/
theorem constant_answer_block (n : Nat) :
    (List.range n).countP (fun _ ↦ true) = n ∧
      (List.range n).countP (fun e ↦ decide (e = 0)) ≤ 1 := by
  constructor
  · simp
  · have h : (List.range n).count 0 ≤ 1 :=
      List.nodup_iff_count.mp List.nodup_range 0
    calc
      _ = (List.range n).count 0 := by
        rw [List.count_eq_countP]
        apply List.countP_congr
        intro e _
        simp
      _ ≤ 1 := h

end TokenLib.Alignment
