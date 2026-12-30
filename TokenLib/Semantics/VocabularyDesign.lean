-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.TokenExtension

/-!
# Exact vocabulary design with a slot budget

A phrase is a nonempty sequence of old IDs. One new tagged symbol stands for
its whole expansion. Given a corpus of separate rows and at most K new symbols,
minimize total encoded symbol count, then minimize the number of new symbols.
Ties prefer earlier candidate indices. Repeated rows give integer weights.
The objective excludes dictionary storage, byte cost and training effects.

The inner optimization uses TokenExtension's shortest reversible parse of each
row. The outer optimization branches over allowed additions. For unrestricted
invention it suffices to consider distinct contiguous phrases of length at
least two in individual rows. The reduction even handles competing dictionaries
that contain unused phrases, singletons or duplicates.
-/

namespace TokenLib.VocabularyDesign

open TokenExtension

abbrev Phrase (α : Type) := α × List α

variable {α : Type}

/-- Generate by increasing start position, then increasing length. -/
def rowPool : List α → List (Phrase α)
  | [] => []
  | x :: xs => ((List.range xs.length).map (fun i => (x, xs.take (i+1)))) ++ rowPool xs

theorem mem_rowPool (p : Phrase α) (xs : List α) :
    p ∈ rowPool xs ↔ p.2 ≠ [] ∧ ∃ l r, xs = l ++ p.1 :: (p.2 ++ r) := by
  induction xs with
  | nil => simp [rowPool]
  | cons x xs ih =>
    rw [rowPool, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨hne, l, r, he⟩)
      · have hl := List.mem_range.mp hi
        refine ⟨?_, [], xs.drop (i+1), by simp⟩
        change xs.take (i+1) ≠ []
        rw [Ne, List.take_eq_nil_iff]
        exact fun h => by rcases h with h | h <;> simp_all
      · exact ⟨hne, x :: l, r, congrArg (List.cons x) he⟩
    · rintro ⟨hne, l, r, he⟩
      cases l with
      | nil =>
        have hc := List.cons.inj he
        have hl := List.length_pos_iff.mpr hne
        refine Or.inl ⟨p.2.length - 1, List.mem_range.mpr ?_, ?_⟩
        · rw [hc.2, List.length_append]; omega
        · rw [hc.1, hc.2, Nat.sub_add_cancel hl, List.take_left]
      | cons y l =>
        exact Or.inr ⟨hne, l, r, (List.cons.inj he).2⟩

section
variable [DecidableEq α]

def pool (corpus : List (List α)) : List (Phrase α) :=
  (corpus.flatMap rowPool).eraseDups

theorem mem_pool (corpus : List (List α)) (p : Phrase α) :
    p ∈ pool corpus ↔ ∃ xs ∈ corpus, p.2 ≠ [] ∧ ∃ l r, xs = l ++ p.1 :: (p.2 ++ r) := by
  simp only [pool, List.mem_eraseDups, List.mem_flatMap, mem_rowPool]

private theorem distinct {β : Type} [BEq β] [LawfulBEq β] (xs : List β) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.Sublist xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    have hi := distinct (xs.filter (fun b => !(b == x)))
    exact ⟨⟨by simp, hi.1⟩, (hi.2.trans List.filter_sublist).cons_cons x⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == x)) xs
  simp only [List.length_cons]
  omega

theorem pool_nodup (corpus : List (List α)) : (pool corpus).Nodup :=
  (distinct _).1

variable {β : Type}

/-- The dictionary is shared, but parsing always restarts at a row boundary. -/
def totalCost (book : Book α β) : List (List α) → List β → Nat
  | [], _ => 0
  | xs :: rest, dict => (encode book dict xs).length + totalCost book rest dict

def cost (corpus : List (List α)) (dict : List (Phrase α)) : Nat :=
  totalCost id corpus dict

/-- Lexicographic comparison of symbol count and dictionary size. -/
abbrev NoWorse (corpus : List (List α)) (a b : List (Phrase α)) : Prop :=
  cost corpus a ≤ cost corpus b ∧ (cost corpus a = cost corpus b → a.length ≤ b.length)

theorem noWorse_trans {corpus : List (List α)} {a b c : List (Phrase α)}
    (hab : NoWorse corpus a b) (hbc : NoWorse corpus b c) : NoWorse corpus a c := by
  unfold NoWorse at *
  omega

/-- Search the include branch first. The first exact tie survives. -/
def search (corpus : List (List α)) (chosen : List (Phrase α)) :
    List (Phrase α) → Nat → List (Phrase α)
  | [], _ => chosen
  | _ :: _, 0 => chosen
  | p :: ps, k + 1 =>
    let take := search corpus (chosen ++ [p]) ps k
    let skip := search corpus chosen ps (k+1)
    if NoWorse corpus take skip then take else skip

theorem search_spec (corpus : List (List α)) (chosen rest : List (Phrase α)) (k : Nat) :
    let out := search corpus chosen rest k
    (∃ extra, extra.Sublist rest ∧ extra.length ≤ k ∧ out = chosen ++ extra) ∧
    ∀ r, r.Sublist rest → r.length ≤ k → NoWorse corpus out (chosen ++ r) := by
  induction rest generalizing chosen k with
  | nil => simp [search, NoWorse]
  | cons p ps ih =>
    cases k with
    | zero =>
      refine ⟨⟨[], by simp, by simp, by simp [search]⟩, ?_⟩
      intro r _ hr
      have h := List.eq_nil_of_length_eq_zero (by omega : r.length = 0)
      simp [h, search, NoWorse]
    | succ k =>
      let a := search corpus (chosen ++ [p]) ps k
      let b := search corpus chosen ps (k+1)
      let out := if NoWorse corpus a b then a else b
      have ha : NoWorse corpus out a := by
        unfold out
        split <;> unfold NoWorse at * <;> omega
      have hb : NoWorse corpus out b := by
        unfold out
        split <;> unfold NoWorse at * <;> omega
      obtain ⟨⟨as, h1, h2, h3⟩, h4⟩ := ih (chosen ++ [p]) k
      obtain ⟨⟨bs, h5, h6, h7⟩, h8⟩ := ih chosen (k+1)
      simp only [search]
      constructor
      · split
        · exact ⟨p :: as, h1.cons_cons p, Nat.succ_le_succ h2, by simpa using h3⟩
        · exact ⟨bs, h5.cons p, h6, h7⟩
      · intro r hs hr
        rcases List.sublist_cons_iff.mp hs with h | ⟨s, rfl, ht0⟩
        · exact noWorse_trans hb (h8 r h hr)
        · have ht := h4 s ht0 (Nat.le_of_succ_le_succ hr)
          rw [List.append_assoc, List.singleton_append] at ht
          exact noWorse_trans ha ht

def choose (corpus : List (List α)) (candidates : List (Phrase α)) (slots : Nat) :=
  search corpus [] candidates slots

theorem choose_spec (corpus : List (List α)) (candidates : List (Phrase α)) (slots : Nat) :
    let out := choose corpus candidates slots
    out.Sublist candidates ∧ out.length ≤ slots ∧
    ∀ rival, rival.Sublist candidates → rival.length ≤ slots → NoWorse corpus out rival := by
  obtain ⟨⟨extra, he, hl, ho⟩, h⟩ := search_spec corpus [] candidates slots
  simp only [List.nil_append] at ho h
  subst extra
  exact ⟨he, hl, h⟩

omit [DecidableEq α] in
/-- Every parse in a competing book can be copied at the same cost using
only the multi-ID phrases it actually uses. Singletons become literals. -/
theorem copy_parse (book : Book α β) (ids : List β) (kept : List (Phrase α))
    (xs : List α) (hc : ∀ i ∈ ids, book i ∈ rowPool xs → book i ∈ kept)
    (zs : List (α ⊕ β)) (ha : Allowed ids zs) (hx : ∃ l, xs = l ++ expand book zs) :
    ∃ ys, Allowed kept ys ∧ expand id ys = expand book zs ∧ ys.length = zs.length := by
  induction zs with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons z zs ih =>
    obtain ⟨l, hl⟩ := hx
    have ht : ∃ u, xs = u ++ expand book zs :=
      ⟨l ++ word book z, by simpa only [List.append_assoc, expand, List.flatMap_cons] using hl⟩
    cases z with
    | inl x =>
      obtain ⟨ys, hy, he, hlen⟩ := ih ha ht
      exact ⟨.inl x :: ys, hy, congrArg (List.cons x) he, congrArg Nat.succ hlen⟩
    | inr i =>
      obtain ⟨ys, hy, he, hlen⟩ := ih ha.2 ht
      by_cases h : (book i).2 = []
      · refine ⟨.inl (book i).1 :: ys, hy, ?_, congrArg Nat.succ hlen⟩
        change (book i).1 :: expand id ys = (book i).1 :: ((book i).2 ++ expand book zs)
        rw [h, he, List.nil_append]
      · have hm := hc i ha.1 ((mem_rowPool _ _).mpr ⟨h, l, expand book zs, hl⟩)
        refine ⟨.inr (book i) :: ys, ⟨hm, hy⟩, ?_, congrArg Nat.succ hlen⟩
        exact congrArg (fun cs => word book (.inr i) ++ cs) he

/-- Removing non-occurring phrases is safe even with overlapping matches. -/
theorem cost_le_of_cover (book : Book α β) (ids : List β) (kept : List (Phrase α))
    (corpus : List (List α)) (hc : ∀ i ∈ ids, book i ∈ pool corpus → book i ∈ kept) :
    cost corpus kept ≤ totalCost book corpus ids := by
  unfold cost
  induction corpus with
  | nil => exact Nat.le_refl _
  | cons xs rest ih =>
    rw [totalCost, totalCost]
    apply Nat.add_le_add
    · have ho := optimal book ids xs
      have hs (i : β) (hi : i ∈ ids) (hm : book i ∈ rowPool xs) : book i ∈ kept := by
        exact hc i hi ((mem_pool _ _).mpr ⟨xs, List.mem_cons_self, (mem_rowPool _ _).mp hm⟩)
      obtain ⟨ys, hy, he, hlen⟩ := copy_parse book ids kept xs hs _ ho.1 ⟨[], ho.2.1.symm⟩
      exact Nat.le_trans ((optimal id kept xs).2.2 ys hy (he.trans ho.2.1)) (Nat.le_of_eq hlen)
    · apply ih
      intro i hi hm
      obtain ⟨row, hr, he⟩ := (mem_pool _ _).mp hm
      exact hc i hi ((mem_pool _ _).mpr ⟨row, List.mem_cons_of_mem _ hr, he⟩)

/-- Any competing vocabulary whose relevant phrases are among the candidates
can be put in candidate order with no more slots and no longer parses. -/
theorem reduce_book (corpus : List (List α)) (candidates : List (Phrase α))
    (book : Book α β) (ids : List β)
    (hc : ∀ i ∈ ids, book i ∈ pool corpus → book i ∈ candidates) :
    ∃ kept, kept.Sublist candidates ∧ kept.Nodup ∧ kept.length ≤ ids.length ∧
      cost corpus kept ≤ totalCost book corpus ids := by
  let kept := candidates.eraseDups.filter (fun p => decide (p ∈ ids.map book))
  have hs : kept.Sublist candidates.eraseDups := List.filter_sublist
  have hd := hs.nodup (distinct _).1
  refine ⟨kept, hs.trans (distinct _).2, hd, ?_, ?_⟩
  · have sub : kept ⊆ ids.map book := by
      intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    simpa only [List.length_map] using hd.length_le_of_subset sub
  · apply cost_le_of_cover
    intro i hi hm
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (hc i hi hm),
      decide_eq_true (List.mem_map_of_mem hi)⟩

/-- Exact optimality against arbitrary name types and orderings. No assumption
of distinct expansions, or even distinct competing IDs, is needed. -/
theorem choose_optimal (corpus : List (List α)) (candidates : List (Phrase α))
    (slots : Nat) (book : Book α β) (ids : List β) (hl : ids.length ≤ slots)
    (hc : ∀ i ∈ ids, book i ∈ pool corpus → book i ∈ candidates) :
    let out := choose corpus candidates slots
    cost corpus out ≤ totalCost book corpus ids ∧
    (cost corpus out = totalCost book corpus ids → out.length ≤ ids.length) := by
  obtain ⟨kept, hs, _, hk, hcost⟩ := reduce_book corpus candidates book ids hc
  have h := (choose_spec corpus candidates slots).2.2 kept hs (Nat.le_trans hk hl)
  exact ⟨Nat.le_trans h.1 hcost, fun he =>
    Nat.le_trans (h.2 (Nat.le_antisymm h.1 (he.symm ▸ hcost))) hk⟩

/-- Unrestricted phrase invention. Each row contributes its own substrings. -/
def invent (corpus : List (List α)) (slots : Nat) : List (Phrase α) :=
  choose corpus (pool corpus) slots

theorem invent_valid (corpus : List (List α)) (slots : Nat) :
    let out := invent corpus slots
    out.Nodup ∧ out.length ≤ slots ∧
    (∀ p ∈ out, p ∈ pool corpus) ∧
    ∀ xs, Allowed out (encode id out xs) ∧ expand id (encode id out xs) = xs := by
  have h := choose_spec corpus (pool corpus) slots
  exact ⟨h.1.nodup (pool_nodup corpus), h.2.1, fun _ hp => h.1.subset hp,
    fun xs => ⟨(optimal _ _ xs).1, roundtrip _ _ xs⟩⟩

/-- Full finite reduction. The competing book may name arbitrary nonempty
phrases over the old alphabet, including phrases absent from every row. -/
theorem invent_optimal (corpus : List (List α)) (slots : Nat)
    (book : Book α β) (ids : List β) (hl : ids.length ≤ slots) :
    let out := invent corpus slots
    cost corpus out ≤ totalCost book corpus ids ∧
    (cost corpus out = totalCost book corpus ids → out.length ≤ ids.length) :=
  choose_optimal corpus (pool corpus) slots book ids hl (fun _ _ h => h)

/-- Even a noisy user-supplied candidate list cannot cause a wasted slot.
An optimal shortest list discards duplicate, single-ID and absent phrases. -/
theorem choose_useful (corpus : List (List α)) (candidates : List (Phrase α)) (slots : Nat) :
    let out := choose corpus candidates slots
    out.Nodup ∧ out ⊆ pool corpus := by
  let out := choose corpus candidates slots
  let keep := out.eraseDups.filter (fun p => decide (p ∈ pool corpus))
  have hs : keep.Sublist out.eraseDups := List.filter_sublist
  have hd := distinct out
  have sub := hs.trans hd.2
  have hv := choose_spec corpus candidates slots
  have hl := hv.2.2 keep (sub.trans hv.1) (Nat.le_trans sub.length_le hv.2.1)
  have hc : cost corpus keep ≤ cost corpus out := by
    apply cost_le_of_cover
    intro p hp hm
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, decide_eq_true hm⟩
  have heq := sub.eq_of_length_le (hl.2 (Nat.le_antisymm hl.1 hc))
  have hk : keep ⊆ pool corpus := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  change out.Nodup ∧ out ⊆ pool corpus
  exact heq ▸ And.intro (hs.nodup hd.1) hk

/-- A competitor can supply any admissible parses, including suboptimal ones. -/
theorem parses_bound (book : Book α β) (ids : List β) (ys : List (List (α ⊕ β)))
    (ha : ∀ zs ∈ ys, Allowed ids zs) :
    totalCost book (ys.map (expand book)) ids ≤ (ys.map List.length).sum := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons zs ys ih =>
    rw [List.forall_mem_cons] at ha
    rw [List.map_cons, totalCost, List.map_cons, List.sum_cons]
    exact Nat.add_le_add ((optimal book ids _).2.2 zs ha.1 rfl) (ih ha.2)

/-- A symbol budget is achievable for the entire corpus iff the chosen
dictionary achieves it. This quantifies over every type of fresh ID, choice
of expansions and reversible parsing, including noncanonical parses. -/
theorem attainable_iff (corpus : List (List α)) (slots budget : Nat) :
    (∃ (γ : Type) (book : Book α γ) (ids : List γ) (ys : List (List (α ⊕ γ))),
      ids.length ≤ slots ∧ (∀ zs ∈ ys, Allowed ids zs) ∧ ys.map (expand book) = corpus ∧
      (ys.map List.length).sum ≤ budget) ↔
    cost corpus (invent corpus slots) ≤ budget := by
  constructor
  · rintro ⟨_, book, ids, ys, hk, ha, rfl, hb⟩
    exact Nat.le_trans (invent_optimal _ _ book ids hk).1
      (Nat.le_trans (parses_bound book ids ys ha) hb)
  · intro hb
    let out := invent corpus slots
    refine ⟨Phrase α, id, out, corpus.map (encode id out), (invent_valid _ _).2.1, ?_, ?_, ?_⟩
    · intro zs hz
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hz
      exact (optimal _ _ _).1
    · simp [List.map_map, Function.comp_def, roundtrip]
    · have he (xss : List (List α)) :
          ((xss.map (encode id out)).map List.length).sum = totalCost id xss out := by
        induction xss with
        | nil => rfl
        | cons xs xss ih => rw [List.map_cons, List.map_cons, List.sum_cons, totalCost, ih]
      rw [he]
      exact hb

/-- Repeating a corpus gives integer row weights while retaining its boundaries. -/
def repeatRows (n : Nat) (corpus : List (List α)) : List (List α) :=
  (List.replicate n corpus).flatten

theorem repeat_cost (n : Nat) (corpus : List (List α)) (dict : List (Phrase α)) :
    cost (repeatRows n corpus) dict = n * cost corpus dict := by
  have append (xs ys : List (List α)) :
      cost (xs ++ ys) dict = cost xs dict + cost ys dict := by
    unfold cost
    induction xs with
    | nil => simp [totalCost]
    | cons x xs ih => simp only [List.cons_append, totalCost, ih, Nat.add_assoc]
  unfold repeatRows
  induction n with
  | zero => simp [cost, totalCost]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, append, ih, Nat.succ_mul, Nat.add_comm]

/-- The optimal cost scales exactly. This does not enumerate the enlarged pool. -/
theorem repeat_optimum (n : Nat) (corpus : List (List α)) (slots : Nat) :
    let rows := repeatRows n corpus
    cost rows (invent rows slots) = n * cost corpus (invent corpus slots) := by
  let rows := repeatRows n corpus
  apply Nat.le_antisymm
  · have h : cost rows (invent rows slots) ≤ cost rows (invent corpus slots) :=
      (invent_optimal rows slots id _ (invent_valid corpus slots).2.1).1
    exact Nat.le_trans h (Nat.le_of_eq (repeat_cost n corpus _))
  · have h : cost corpus (invent corpus slots) ≤ cost corpus (invent rows slots) :=
      (invent_optimal corpus slots id _ (invent_valid rows slots).2.1).1
    exact Nat.le_trans (Nat.mul_le_mul_left n h) (Nat.le_of_eq (repeat_cost n corpus _).symm)

end
end TokenLib.VocabularyDesign
