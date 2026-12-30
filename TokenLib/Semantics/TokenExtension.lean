-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Trilock

/-!
# Shortest reversible overlays on an existing ID stream

A book assigns a nonempty old-ID phrase to each new ID. The sum type reserves
a fresh tag for the new IDs. An enabled list specifies which IDs may be used.
Every symbol costs one, including a literal. The suffix table stores an
optimal witness for every suffix, allowing arbitrary overlapping phrases.

All counts are abstract symbol counts. A transport format must still encode
the tags and share the book. No model vocabulary or training is assumed.
-/

namespace TokenLib.TokenExtension

variable {α β : Type}

/-- The head makes empty phrases unrepresentable. -/
abbrev Book (α β : Type) := β → α × List α

def word (book : Book α β) : α ⊕ β → List α
  | .inl x => [x]
  | .inr i => (book i).1 :: (book i).2

def expand (book : Book α β) (zs : List (α ⊕ β)) : List α :=
  zs.flatMap (word book)

def Allowed (ids : List β) : List (α ⊕ β) → Prop
  | [] => True
  | .inl _ :: zs => Allowed ids zs
  | .inr i :: zs => i ∈ ids ∧ Allowed ids zs

def Optimal (book : Book α β) (ids : List β) (xs : List α) (zs : List (α ⊕ β)) : Prop :=
  Allowed ids zs ∧ expand book zs = xs ∧
    ∀ ys, Allowed ids ys → expand book ys = xs → zs.length ≤ ys.length

/-- The empty suffix and offsets beyond it have the empty witness. -/
def entry (tab : List (List (α ⊕ β))) (k : Nat) : List (α ⊕ β) :=
  tab[k]?.getD []

section Solver

variable [DecidableEq α] (book : Book α β) (x : α) (xs : List α) (tab : List (List (α ⊕ β)))

/-- Compare every matching first macro with the literal and all other matches.
Equal lengths favor the first matching entry in the enabled list. -/
def scan : List β → List (α ⊕ β)
  | [] => .inl x :: entry tab 0
  | i :: is =>
    let prev := scan is
    let alt := Sum.inr i :: entry tab (book i).2.length
    if (book i).1 = x ∧ xs.take (book i).2.length = (book i).2 ∧
        alt.length ≤ prev.length then alt else prev

theorem scan_valid (ids : List β)
    (ht : ∀ k, Optimal book ids (xs.drop k) (entry tab k))
    (is : List β) (hs : ∀ i ∈ is, i ∈ ids) :
    Allowed ids (scan book x xs tab is) ∧ expand book (scan book x xs tab is) = x :: xs := by
  induction is with
  | nil =>
    exact ⟨(ht 0).1, congrArg (List.cons x) (ht 0).2.1⟩
  | cons i is ih =>
    simp only [scan]
    split
    · rename_i h
      refine ⟨⟨hs i List.mem_cons_self, (ht (book i).2.length).1⟩, ?_⟩
      change (book i).1 :: ((book i).2 ++ expand book (entry tab (book i).2.length)) = x :: xs
      rw [h.1, (ht _).2.1]
      exact congrArg (List.cons x) ((congrArg (fun p => p ++ xs.drop (book i).2.length)
        h.2.1.symm).trans (List.take_append_drop _ xs))
    · exact ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))

theorem scan_le_literal (ids : List β) :
    (scan book x xs tab ids).length ≤ (entry tab 0).length + 1 := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [scan]
    split
    · rename_i h
      exact Nat.le_trans h.2.2 ih
    · exact ih

theorem scan_le_match (ids : List β) (i : β) (hi : i ∈ ids)
    (hh : (book i).1 = x) (ht : xs.take (book i).2.length = (book i).2) :
    (scan book x xs tab ids).length ≤ (entry tab (book i).2.length).length + 1 := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    simp only [scan, List.length_cons]
    rcases List.mem_cons.mp hi with rfl | hm
    · split
      · exact Nat.le_refl _
      · rename_i h
        exact Nat.le_of_not_ge (fun hle => h ⟨hh, ht, hle⟩)
    · split
      · rename_i h
        exact Nat.le_trans h.2.2 (ih hm)
      · exact ih hm

theorem scan_optimal (ids : List β)
    (ht : ∀ k, Optimal book ids (xs.drop k) (entry tab k)) :
    Optimal book ids (x :: xs) (scan book x xs tab ids) := by
  obtain ⟨ha, he⟩ := scan_valid book x xs tab ids ht ids (fun _ h => h)
  refine ⟨ha, he, ?_⟩
  intro ys hy hex
  cases ys with
  | nil => contradiction
  | cons t ys =>
    cases t with
    | inl a =>
      have hr := (List.cons.inj (show a :: expand book ys = x :: xs from hex)).2
      exact Nat.le_trans (scan_le_literal book x xs tab ids)
        (Nat.succ_le_succ ((ht 0).2.2 ys hy hr))
    | inr i =>
      change (book i).1 :: ((book i).2 ++ expand book ys) = x :: xs at hex
      obtain ⟨hh, hr⟩ := List.cons.inj hex
      apply Nat.le_trans (scan_le_match book x xs tab ids i hy.1 hh (by rw [← hr, List.take_left]))
      exact Nat.succ_le_succ ((ht (book i).2.length).2.2 ys hy.2 (by rw [← hr, List.drop_left]))

def table (ids : List β) : List α → List (List (α ⊕ β))
  | [] => []
  | a :: as =>
    let tail := table ids as
    scan book a as tail ids :: tail

theorem table_optimal (ids : List β) (input : List α) (k : Nat) :
    Optimal book ids (input.drop k) (entry (table book ids input) k) := by
  induction input generalizing k with
  | nil =>
    simp only [table, entry, List.getElem?_nil, Option.getD_none, List.drop_nil]
    exact ⟨trivial, rfl, fun _ _ _ => Nat.zero_le _⟩
  | cons a as ih =>
    cases k with
    | zero => exact scan_optimal book a as (table book ids as) ids ih
    | succ k => exact ih k

def encode (ids : List β) (input : List α) : List (α ⊕ β) :=
  entry (table book ids input) 0

theorem optimal (ids : List β) (input : List α) :
    Optimal book ids input (encode book ids input) :=
  table_optimal book ids input 0

theorem roundtrip (ids : List β) (input : List α) :
    expand book (encode book ids input) = input :=
  (optimal book ids input).2.1

end Solver

/-- Exactly how many old symbols a particular segmentation saves. -/
def savings (book : Book α β) : List (α ⊕ β) → Nat
  | [] => 0
  | .inl _ :: zs => savings book zs
  | .inr i :: zs => (book i).2.length + savings book zs

theorem accounting (book : Book α β) (zs : List (α ⊕ β)) :
    (expand book zs).length = zs.length + savings book zs := by
  induction zs with
  | nil => rfl
  | cons t zs ih =>
    cases t <;> simp only [expand, List.flatMap_cons, word, List.length_append,
      List.length_cons, List.length_nil, savings] at * <;> omega

theorem exact_savings [DecidableEq α] (book : Book α β) (ids : List β) (input : List α) :
    input.length = (encode book ids input).length + savings book (encode book ids input) := by
  have h := accounting book (encode book ids input)
  rw [roundtrip] at h
  exact h

theorem capacity (book : Book α β) (ids : List β) (m : Nat)
    (hcap : ∀ i ∈ ids, (book i).2.length ≤ m) (zs : List (α ⊕ β)) (ha : Allowed ids zs) :
    (expand book zs).length ≤ zs.length * (m + 1) := by
  induction zs with
  | nil => simp [expand]
  | cons t zs ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases t with
    | inl x =>
      change (expand book zs).length + 1 ≤ _
      have := ih ha
      omega
    | inr i =>
      change ((book i).2 ++ expand book zs).length + 1 ≤ _
      rw [List.length_append]
      have := ih ha.2
      have := hcap i ha.1
      omega

/-- A longest enabled phrase, repeated arbitrarily often, attains capacity
even when its occurrences overlap or other segmentations exist. -/
theorem capacity_attained [DecidableEq α] (book : Book α β) (ids : List β)
    (i : β) (hi : i ∈ ids) (hmax : ∀ j ∈ ids, (book j).2.length ≤ (book i).2.length)
    (n : Nat) :
    let input := expand book (List.replicate n (.inr i))
    input.length = n * ((book i).2.length + 1) ∧ (encode book ids input).length = n := by
  have h : ∀ k : Nat, Allowed (α := α) ids (List.replicate k (.inr i)) ∧
      (expand book (List.replicate k (.inr i))).length = k * ((book i).2.length + 1) := by
    intro k
    induction k with
    | zero => simp [Allowed, expand]
    | succ k ih =>
      rw [List.replicate_succ, Nat.succ_mul]
      refine ⟨⟨hi, ih.1⟩, ?_⟩
      change ((book i).2 ++ expand book (List.replicate k (.inr i))).length + 1 = _
      rw [List.length_append, ih.2]
      omega
  intro input
  have ho := optimal book ids input
  refine ⟨(h n).2, Nat.le_antisymm ?_ ?_⟩
  · simpa using ho.2.2 _ (h n).1 rfl
  · have hc := capacity book ids _ hmax _ ho.1
    rw [ho.2.1, show input.length = _ from (h n).2] at hc
    exact Nat.le_of_mul_le_mul_right hc (Nat.succ_pos _)

/-- A macro is replaceable by one symbol if it is already a literal or
a retained ID has the same expansion. -/
def Covered (book : Book α β) (kept : List β) (i : β) : Prop :=
  (book i).2 = [] ∨ ∃ j ∈ kept, book j = book i

theorem covered_iff (book : Book α β) (kept : List β) (i : β) :
    Covered book kept i ↔
      ∃ zs, Allowed kept zs ∧ expand book zs = word book (.inr i) ∧ zs.length ≤ 1 := by
  constructor
  · rintro (h | ⟨j, hj, he⟩)
    · exact ⟨[.inl (book i).1], trivial, by simp [expand, word, h], Nat.le_refl _⟩
    · exact ⟨[.inr j], ⟨hj, trivial⟩, by simp [expand, word, he], Nat.le_refl _⟩
  · rintro ⟨zs, ha, he, hl⟩
    cases zs with
    | nil => contradiction
    | cons t ts =>
      have ht : ts = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl; omega)
      subst ts
      cases t with
      | inl x =>
        simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          word, List.cons.injEq] at he
        exact Or.inl he.2.symm
      | inr j =>
        simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          word, List.cons.injEq] at he
        exact Or.inr ⟨j, ha.1, Prod.ext he.1 he.2⟩

theorem simulate (book : Book α β) (ids kept : List β)
    (hc : ∀ i ∈ ids, Covered book kept i) (zs : List (α ⊕ β)) (ha : Allowed ids zs) :
    ∃ ys, Allowed kept ys ∧ expand book ys = expand book zs ∧ ys.length = zs.length := by
  induction zs with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons t zs ih =>
    cases t with
    | inl x =>
      obtain ⟨ys, hy, he, hl⟩ := ih ha
      exact ⟨.inl x :: ys, hy, congrArg (List.cons x) he, congrArg Nat.succ hl⟩
    | inr i =>
      obtain ⟨ys, hy, he, hl⟩ := ih ha.2
      rcases hc i ha.1 with h | ⟨j, hj, hj'⟩
      · refine ⟨.inl (book i).1 :: ys, hy, ?_, congrArg Nat.succ hl⟩
        change (book i).1 :: expand book ys = (book i).1 :: ((book i).2 ++ expand book zs)
        rw [h, List.nil_append, he]
      · refine ⟨.inr j :: ys, ⟨hj, hy⟩, ?_, congrArg Nat.succ hl⟩
        change (book j).1 :: ((book j).2 ++ expand book ys) =
          (book i).1 :: ((book i).2 ++ expand book zs)
        rw [hj', he]

/-- A finite comparison decides domination on *all* old-ID inputs.
Necessity needs only the individual phrases as test inputs. -/
theorem dominates_iff [DecidableEq α] (book : Book α β) (ids kept : List β) :
    (∀ xs, (encode book kept xs).length ≤ (encode book ids xs).length) ↔
      ∀ i ∈ ids, Covered book kept i := by
  constructor
  · intro h i hi
    let xs := word book (.inr i)
    have ho := optimal book kept xs
    apply (covered_iff book kept i).mpr
    refine ⟨_, ho.1, ho.2.1, Nat.le_trans (h xs) ?_⟩
    exact (optimal book ids xs).2.2 [.inr i] ⟨hi, trivial⟩ (by simp [expand, xs])
  · intro hc xs
    have ho := optimal book ids xs
    obtain ⟨ys, hy, he, hl⟩ := simulate book ids kept hc _ ho.1
    exact Nat.le_trans ((optimal book kept xs).2.2 ys hy (he.trans ho.2.1)) (Nat.le_of_eq hl)

theorem prune_iff [DecidableEq α] (book : Book α β) (ids kept : List β)
    (sub : ∀ i ∈ kept, i ∈ ids) :
    (∀ xs, (encode book kept xs).length = (encode book ids xs).length) ↔
      ∀ i ∈ ids, Covered book kept i := by
  have rev := (dominates_iff book kept ids).mpr (fun i hi => Or.inr ⟨i, sub i hi, rfl⟩)
  exact ⟨fun h => (dominates_iff book ids kept).mp (fun xs => Nat.le_of_eq (h xs)),
    fun h xs => Nat.le_antisymm ((dominates_iff book ids kept).mpr h xs) (rev xs)⟩

/-- The right-hand dictionary must never cost more than the left-hand one. -/
def dominanceToken [DecidableEq α] (book : Book α β) : SemanticToken (List β × List β) where
  key := "OVERLAY_COUNT_DOMINANCE"
  meaning p := ∀ xs, (encode book p.2 xs).length ≤ (encode book p.1 xs).length
  check p := p.1.all fun i =>
    decide ((book i).2 = []) || p.2.any fun j => decide (book j = book i)
  correct p := by
    rw [dominates_iff]
    simp [Covered]

/-- If serialization coalesces a macro with a literal, correct decoding
on all admissible streams forces that macro to mean exactly the literal. -/
theorem collision {γ : Type} (book : Book α β) (ids : List β)
    (emit : α ⊕ β → γ) (read : List γ → List α)
    (ok : ∀ zs, Allowed ids zs → read (zs.map emit) = expand book zs)
    (i : β) (hi : i ∈ ids) (a : α) (h : emit (.inr i) = emit (.inl a)) :
    word book (.inr i) = [a] := by
  have hm := ok [.inr i] ⟨hi, trivial⟩
  have hl := ok [.inl a] trivial
  simp only [List.map_cons, List.map_nil, h, expand, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hm hl
  exact hm.symm.trans hl

end TokenLib.TokenExtension
