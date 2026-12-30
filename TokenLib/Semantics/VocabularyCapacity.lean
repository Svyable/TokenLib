-- SPDX-License-Identifier: 0BSD
import Std
import Lean.Elab.Tactic.Omega

/-!
# How many inputs must split?

On distinct inputs, a round trip makes the one-token outputs distinct. An ID
may be legal inside a sequence yet impossible as the entire encoding of one
input. Reserve such IDs separately before counting the remaining capacity.

The vocabulary sizes in the numerical corollaries are hypotheses. In particular,
using 128 exclusions requires showing that the 128 high single-byte pieces
cannot individually encode an input. Their numeric token IDs can be arbitrary.
-/

namespace TokenLib.VocabularyCapacity

variable {α β : Type}

def singleton? : List β → Option β
  | [i] => some i
  | _ => none

theorem singleton_iff (w : List β) (i : β) : singleton? w = some i ↔ w = [i] := by
  cases w with
  | nil => simp [singleton?]
  | cons a t => cases t <;> simp [singleton?]

def used (enc : α → List β) (xs : List α) : List β :=
  xs.filterMap fun x => singleton? (enc x)

def splitInputs (enc : α → List β) (xs : List α) : List α :=
  xs.filter fun x => decide (2 ≤ (enc x).length)

theorem mem_used (enc : α → List β) (xs : List α) (i : β) :
    i ∈ used enc xs ↔ ∃ x ∈ xs, enc x = [i] := by
  simp [used, singleton_iff]

theorem accounting (enc : α → List β) (xs : List α)
    (hne : ∀ x ∈ xs, enc x ≠ []) :
    (used enc xs).length + (splitInputs enc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => hne y (List.mem_cons_of_mem x hy))
    have hx := hne x List.mem_cons_self
    unfold used splitInputs at ht ⊢
    cases he : enc x with
    | nil => contradiction
    | cons i t =>
      cases t <;> simp [he, singleton?] at ht ⊢ <;> omega

theorem used_nodup (enc : α → List β) (dec : List β → Option α) (xs : List α)
    (hd : xs.Nodup) (hrt : ∀ x ∈ xs, dec (enc x) = some x) :
    (used enc xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    have hs := ih ht (fun y hy => hrt y (List.mem_cons_of_mem x hy))
    cases he : singleton? (enc x) with
    | none => simpa [used, he] using hs
    | some i =>
      have hx := hrt x List.mem_cons_self
      rw [(singleton_iff _ _).mp he] at hx
      have hi : i ∉ used enc xs := by
        intro h
        obtain ⟨y, hy, hyi⟩ := (mem_used _ _ _).mp h
        have hh := hrt y (List.mem_cons_of_mem x hy)
        rw [hyi, hx] at hh
        exact hn ((Option.some.inj hh).symm ▸ hy)
      simpa [used, he] using List.nodup_cons.mpr ⟨hi, hs⟩

/-- Facts needed about one sample and one ordinary vocabulary. Exclusions
apply only to singleton encodings. The decoder may be partial. -/
structure Inventory (α β : Type) where
  inputs : List α
  enc : α → List β
  dec : List β → Option α
  ids : List β
  excluded : List β
  distinct : inputs.Nodup
  nonempty : ∀ x ∈ inputs, enc x ≠ []
  roundtrip : ∀ x ∈ inputs, dec (enc x) = some x
  uniqueIds : ids.Nodup
  uniqueExcluded : excluded.Nodup
  subset : excluded ⊆ ids
  valid : ∀ x ∈ inputs, ∀ i, enc x = [i] → i ∈ ids ∧ i ∉ excluded

variable (d : Inventory α β)

theorem distinct_slots : (used d.enc d.inputs ++ d.excluded).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨used_nodup _ d.dec _ d.distinct d.roundtrip, d.uniqueExcluded, ?_⟩
  intro i hi j hj he
  obtain ⟨x, hx, h⟩ := (mem_used _ _ _).mp hi
  exact (d.valid x hx i h).2 (he.symm ▸ hj)

theorem slots_subset : used d.enc d.inputs ++ d.excluded ⊆ d.ids := by
  intro i hi
  rcases List.mem_append.mp hi with hu | he
  · obtain ⟨x, hx, h⟩ := (mem_used _ _ _).mp hu
    exact (d.valid x hx i h).1
  · exact d.subset he

/-- Rearranged to avoid truncated subtraction when the corpus is small. -/
theorem capacity :
    d.inputs.length + d.excluded.length ≤
      (splitInputs d.enc d.inputs).length + d.ids.length := by
  have h := (distinct_slots d).length_le_of_subset (slots_subset d)
  rw [List.length_append] at h
  have := accounting d.enc d.inputs d.nonempty
  omega

/-- The bound is tight precisely when each nonexcluded ID actually occurs
as a complete one-token encoding. -/
theorem tight_iff :
    d.inputs.length + d.excluded.length =
      (splitInputs d.enc d.inputs).length + d.ids.length ↔
    ∀ i ∈ d.ids, i ∉ d.excluded → ∃ x ∈ d.inputs, d.enc x = [i] := by
  have hc := accounting d.enc d.inputs d.nonempty
  constructor
  · intro he i hi hn
    apply (mem_used _ _ _).mp
    apply Classical.byContradiction
    intro hu
    have hnew : i ∉ used d.enc d.inputs ++ d.excluded := by
      intro h
      exact (List.mem_append.mp h).elim hu hn
    have sub : i :: (used d.enc d.inputs ++ d.excluded) ⊆ d.ids := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi
      · exact slots_subset d hm
    have h := (List.nodup_cons.mpr ⟨hnew, distinct_slots d⟩).length_le_of_subset sub
    rw [List.length_cons, List.length_append] at h
    omega
  · intro hall
    have sub : d.ids ⊆ used d.enc d.inputs ++ d.excluded := by
      intro i hi
      by_cases hn : i ∈ d.excluded
      · exact List.mem_append.mpr (.inr hn)
      · exact List.mem_append.mpr (.inl ((mem_used _ _ _).mpr (hall i hi hn)))
    have h := d.uniqueIds.length_le_of_subset sub
    rw [List.length_append] at h
    have := capacity d
    omega

/-- Conditional on a distinct, nonempty, round-tripping sample of this size. -/
theorem scalar_bounds (hs : d.inputs.length = 1112064) :
    (d.ids.length = 199998 → 912066 + d.excluded.length ≤
      (splitInputs d.enc d.inputs).length) ∧
    (d.ids.length = 100256 → 1011808 + d.excluded.length ≤
      (splitInputs d.enc d.inputs).length) := by
  have := capacity d
  constructor <;> intro h <;> omega

theorem scalar_bounds_128 (hs : d.inputs.length = 1112064)
    (he : d.excluded.length = 128) :
    (d.ids.length = 199998 → 912194 ≤ (splitInputs d.enc d.inputs).length) ∧
    (d.ids.length = 100256 → 1011936 ≤ (splitInputs d.enc d.inputs).length) := by
  have h := scalar_bounds d hs
  omega

end TokenLib.VocabularyCapacity
