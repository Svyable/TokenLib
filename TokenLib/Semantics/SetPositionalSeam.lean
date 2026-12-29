/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.OrderInvariant

/-!
# Set and positional interaction seam

When a supplied integer valuation factors through list membership, extra occurrences are
not extra distinct symbols. The positional Möbius weight changes by one minus sign per
excess occurrence. We normalize only the support representatives, not the positional
subsequence ledger; the signed ledger can be grouped exactly by support class.

This is classical finite inclusion–exclusion on a supplied valuation, not a statement
about token IDs, trained model weights, or intrinsic semantic relatedness.
-/

namespace TokenLib

/-- Lists have the same support precisely when they have the same members. -/
def SameSupport {α : Type} (xs ys : List α) : Prop :=
  ∀ a, a ∈ xs ↔ a ∈ ys

/-- A valuation factors through the support: it ignores order and repetition. -/
def SupportInvariant {α : Type} (v : List α → Int) : Prop :=
  ∀ {xs ys}, SameSupport xs ys → v xs = v ys

/-- Executable support equivalence, checking both finite inclusions. -/
def sameSupportCheck {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

/-- The finite support check has no false positives or negatives. -/
theorem sameSupportCheck_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    sameSupportCheck xs ys = true ↔ SameSupport xs ys := by
  simp only [sameSupportCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩

instance {α : Type} [DecidableEq α] (xs ys : List α) : Decidable (SameSupport xs ys) :=
  decidable_of_iff (sameSupportCheck xs ys = true) (sameSupportCheck_iff xs ys)

/-- Support equality is a typed executable semantic predicate, not a tokenizer identity. -/
def supportEquivalenceToken (α : Type) [DecidableEq α] : SemanticToken (List α × List α) where
  key := "SUPPORT-EQUIVALENCE"
  meaning p := SameSupport p.1 p.2
  check p := sameSupportCheck p.1 p.2
  correct p := sameSupportCheck_iff p.1 p.2

theorem SupportInvariant.orderInvariant {α : Type} {v : List α → Int}
    (h : SupportInvariant v) : OrderInvariant v :=
  fun hp => h (fun _ => hp.mem_iff)

theorem SameSupport.cons {α : Type} {xs ys : List α} (h : SameSupport xs ys)
    (x : α) : SameSupport (x :: xs) (x :: ys) := by
  intro a
  simp only [List.mem_cons, h a]

theorem sameSupport_repeat {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    SameSupport (x :: xs) xs := by
  intro a
  simp only [List.mem_cons]
  exact ⟨fun ha => ha.elim (fun e => e.symm ▸ h) id, Or.inr⟩

theorem directionalDifference_supportInvariant {α : Type} (x : α)
    {v : List α → Int} (h : SupportInvariant v) :
    SupportInvariant (directionalDifference x v) := by
  intro xs ys hs
  unfold directionalDifference
  rw [h (hs.cons x), h hs]

/-- Select the last occurrence of each symbol, in its induced list order. -/
def supportNormalForm {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then supportNormalForm xs else x :: supportNormalForm xs

theorem mem_supportNormalForm {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    a ∈ supportNormalForm xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold supportNormalForm
    split
    · rename_i h
      exact ih.trans (sameSupport_repeat h a).symm
    · simp only [List.mem_cons, ih]

theorem supportNormalForm_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (supportNormalForm xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold supportNormalForm
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_supportNormalForm xs x).mp hm), ih⟩

theorem supportNormalForm_length_le {α : Type} [DecidableEq α] (xs : List α) :
    (supportNormalForm xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold supportNormalForm
    split <;> simp only [List.length_cons] <;> omega

/-- The support coefficient is the finite Möbius coefficient on distinct symbols. -/
def supportWeight {α : Type} [DecidableEq α] (xs : List α) (v : List α → Int) : Int :=
  finiteWeight (supportNormalForm xs) v

/-- The selected representative does not affect the coefficient under support equality. -/
theorem supportWeight_eq_of_sameSupport {α : Type} [DecidableEq α] {xs ys : List α}
    (v : List α → Int) (hv : SupportInvariant v) (h : SameSupport xs ys) :
    supportWeight xs v = supportWeight ys v := by
  apply finiteWeight_perm _ v hv.orderInvariant
  apply (List.perm_ext_iff_of_nodup (supportNormalForm_nodup xs)
    (supportNormalForm_nodup ys)).mpr
  intro a
  rw [mem_supportNormalForm, mem_supportNormalForm]
  exact h a

theorem finiteWeight_neg {α : Type} (xs : List α) (v : List α → Int) :
    finiteWeight xs (fun s => -v s) = -finiteWeight xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [finiteWeight_cons_difference]
    have he : directionalDifference x (fun s => -v s) =
        fun s => -directionalDifference x v s := by
      funext s
      simp only [directionalDifference]
      omega
    rw [he, ih]

theorem directionalDifference_twice_support {α : Type} (x : α) {v : List α → Int}
    (hv : SupportInvariant v) :
    directionalDifference x (directionalDifference x v) =
      fun s => -directionalDifference x v s := by
  funext s
  have he := hv (sameSupport_repeat ((show x ∈ x :: s from List.mem_cons_self)))
  unfold directionalDifference
  rw [he]
  omega

/-- One redundant occurrence negates the entire positional interaction coefficient. -/
theorem finiteWeight_repeat {α : Type} (x : α) (xs : List α) (v : List α → Int)
    (hv : SupportInvariant v) (hx : x ∈ xs) :
    finiteWeight (x :: xs) v = -finiteWeight xs v := by
  induction xs generalizing v with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      simp only [finiteWeight_cons_difference]
      rw [directionalDifference_twice_support x hv, finiteWeight_neg]
    · have hp := finiteWeight_perm (List.Perm.swap y x ys) v hv.orderInvariant
      rw [hp]
      change finiteWeight (x :: ys) (directionalDifference y v) =
        -finiteWeight ys (directionalDifference y v)
      exact ih _ (directionalDifference_supportInvariant y hv) h

/-- Exact positional-to-set Möbius law, including every repeated occurrence. -/
theorem finiteWeight_support_sign {α : Type} [DecidableEq α] (xs : List α)
    (v : List α → Int) (hv : SupportInvariant v) :
    finiteWeight xs v = (-1 : Int) ^ (xs.length - (supportNormalForm xs).length) *
      supportWeight xs v := by
  induction xs generalizing v with
  | nil => simp [supportNormalForm, supportWeight]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have hlen := supportNormalForm_length_le xs
      have he : (x :: xs).length - (supportNormalForm (x :: xs)).length =
          (xs.length - (supportNormalForm xs).length) + 1 := by
        simp only [supportNormalForm, ite_eq_left hx, List.length_cons]
        omega
      rw [finiteWeight_repeat x xs v hv hx, ih v hv, he, Int.pow_succ]
      simp [supportWeight, supportNormalForm, hx, Int.neg_mul, Int.mul_neg]
    · have he : (x :: xs).length - (supportNormalForm (x :: xs)).length =
          xs.length - (supportNormalForm xs).length := by
        simp only [supportNormalForm, ite_eq_right hx, List.length_cons]
        omega
      rw [finiteWeight_cons_difference, ih _ (directionalDifference_supportInvariant x hv), he]
      simp only [supportWeight, supportNormalForm, ite_eq_right hx, finiteWeight_cons_difference]

/-- Sum a function over all positional choices, retaining multiplicity. -/
def positionalSum {α : Type} (xs : List α) (f : List α → Int) : Int :=
  ((positionalSubsets xs).map f).sum

theorem positionalSum_cons {α : Type} (x : α) (xs : List α) (f : List α → Int) :
    positionalSum (x :: xs) f = positionalSum xs f +
      positionalSum xs (fun s => f (x :: s)) := by
  simp only [positionalSum, positionalSubsets, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem positionalSum_neg {α : Type} (xs : List α) (f : List α → Int) :
    positionalSum xs (fun s => -f s) = -positionalSum xs f := by
  induction xs generalizing f with
  | nil => simp [positionalSum, positionalSubsets]
  | cons x xs ih =>
    simp only [positionalSum_cons, ih]
    omega

private theorem shifted_orderInvariant {α : Type} (x : α) {f : List α → Int}
    (hf : OrderInvariant f) : OrderInvariant (fun s => f (x :: s)) :=
  fun h => hf (h.cons x)

/-- Summing an order-invariant function over positional choices commutes with permuting
the input occurrences. -/
theorem positionalSum_perm {α : Type} {xs ys : List α} (h : xs.Perm ys)
    (f : List α → Int) (hf : OrderInvariant f) :
    positionalSum xs f = positionalSum ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih =>
    simp only [positionalSum_cons]
    rw [ih f hf, ih _ (shifted_orderInvariant x hf)]
  | swap x y l =>
    simp only [positionalSum_cons]
    have he : (fun s => f (y :: x :: s)) = fun s => f (x :: y :: s) := by
      funext s
      exact hf (List.Perm.swap x y s)
    rw [he]
    omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ f hf).trans (ih₂ f hf)

/-- The sign law is stable under shifting a positional summand by one symbol. -/
private theorem shifted_repeat {α : Type} (y : α) (f : List α → Int)
    (hf : OrderInvariant f) (h : ∀ x s, x ∈ s → f (x :: s) = -f s) :
    ∀ x s, x ∈ s → f (y :: x :: s) = -f (y :: s) := by
  intro x s hs
  rw [hf (List.Perm.swap x y s)]
  exact h x (y :: s) (List.mem_cons_of_mem y hs)

/-- Redundant input positions cancel in a sum whenever its summands obey the
positional duplicate sign law. -/
theorem positionalSum_repeat_cancel {α : Type} (x : α) (xs : List α)
    (f : List α → Int) (hf : OrderInvariant f)
    (h : ∀ y s, y ∈ s → f (y :: s) = -f s) (hx : x ∈ xs) :
    positionalSum (x :: xs) f = positionalSum xs f := by
  induction xs generalizing f with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | he
    · subst y
      simp only [positionalSum_cons]
      have hh : (fun s => f (x :: x :: s)) = fun s => -f (x :: s) := by
        funext s
        exact h x (x :: s) List.mem_cons_self
      rw [hh, positionalSum_neg]
      omega
    · calc
        positionalSum (x :: y :: ys) f = positionalSum (y :: x :: ys) f :=
          positionalSum_perm (List.Perm.swap y x ys) f hf
        _ = positionalSum (x :: ys) f +
            positionalSum (x :: ys) (fun s => f (y :: s)) := positionalSum_cons _ _ _
        _ = positionalSum ys f + positionalSum ys (fun s => f (y :: s)) := by
          rw [ih f hf h he, ih _ (shifted_orderInvariant y hf) (shifted_repeat y f hf h) he]
        _ = positionalSum (y :: ys) f := (positionalSum_cons _ _ _).symm

theorem positionalSum_normalForm {α : Type} [DecidableEq α] (xs : List α)
    (f : List α → Int) (hf : OrderInvariant f)
    (h : ∀ y s, y ∈ s → f (y :: s) = -f s) :
    positionalSum xs f = positionalSum (supportNormalForm xs) f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [supportNormalForm, ite_eq_left hx]
      rw [positionalSum_repeat_cancel x xs f hf h hx, ih f hf h]
    · simp only [supportNormalForm, ite_eq_right hx, positionalSum_cons]
      rw [ih f hf h, ih _ (shifted_orderInvariant x hf) (shifted_repeat x f hf h)]

/-- Contribution of one support class; all other positional subsets contribute zero. -/
def supportClassWeight {α : Type} [DecidableEq α] (target : List α)
    (v : List α → Int) (s : List α) : Int :=
  if SameSupport s target then finiteWeight s v else 0

/-- Grouping holds separately in every support class, rather than just after
summing over all classes. -/
theorem support_class_grouping {α : Type} [DecidableEq α] (xs target : List α)
    (v : List α → Int) (hv : SupportInvariant v) :
    positionalSum xs (supportClassWeight target v) =
      positionalSum (supportNormalForm xs) (supportClassWeight target v) := by
  apply positionalSum_normalForm
  · intro s t hp
    have he : SameSupport s target ↔ SameSupport t target := by
      constructor <;> intro h a
      · exact hp.mem_iff.symm.trans (h a)
      · exact hp.mem_iff.trans (h a)
    simp only [supportClassWeight, he, finiteWeight_perm hp v hv.orderInvariant]
  · intro x s hx
    have he : SameSupport (x :: s) target ↔ SameSupport s target := by
      constructor <;> intro h a
      · exact (sameSupport_repeat hx a).symm.trans (h a)
      · exact (sameSupport_repeat hx a).trans (h a)
    by_cases hs : SameSupport s target
    · simp only [supportClassWeight, he, ite_eq_left hs, finiteWeight_repeat x s v hv hx]
    · simp only [supportClassWeight, he, ite_eq_right hs, Int.neg_zero]

/-- Ordinary reconstruction may safely enumerate distinct supports after the
duplicate sign cancellation has been established. -/
theorem reconstruct_support {α : Type} [DecidableEq α] (xs : List α)
    (v : List α → Int) (hv : SupportInvariant v) :
    positionalSum (supportNormalForm xs) (fun s => finiteWeight s v) = v xs := by
  rw [positionalSum, reconstruct_positional]
  exact hv (mem_supportNormalForm xs)

/-- The native list subsequence relation is exactly the positional subset enumeration. -/
theorem mem_positionalSubsets_iff_sublist {α : Type} (s xs : List α) :
    s ∈ positionalSubsets xs ↔ s.Sublist xs := by
  constructor
  · intro h
    induction xs generalizing s with
    | nil =>
      simp [positionalSubsets] at h
      subst s
      exact .slnil
    | cons x xs ih =>
      simp only [positionalSubsets, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨t, ht, rfl⟩
      · exact .cons x (ih _ h)
      · exact .cons_cons x (ih _ ht)
  · intro h
    induction h with
    | slnil => simp [positionalSubsets]
    | cons x _ ih => exact List.mem_append_left _ ih
    | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

/-- A duplicate-free input enumerates each support at most once, even when support
is identified only by membership rather than list order. -/
theorem positionalSubsets_support_distinct {α : Type} (xs : List α) (hn : xs.Nodup) :
    (positionalSubsets xs).Pairwise (fun s t => ¬ SameSupport s t) := by
  induction xs with
  | nil => simp [positionalSubsets]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hnot (s : List α) (hs : s ∈ positionalSubsets xs) : x ∉ s :=
      fun h => hx ((mem_positionalSubsets_iff_sublist s xs).mp hs |>.subset h)
    have hp := ih hxs
    simp only [positionalSubsets, List.pairwise_append, List.pairwise_map]
    refine ⟨hp, ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem ?_ hp
      intro s t hs ht hst he
      apply hst
      intro a
      constructor
      · intro ha
        rcases List.mem_cons.mp ((he a).mp (List.mem_cons_of_mem x ha)) with h | h
        · subst a
          exact False.elim (hnot s hs ha)
        · exact h
      · intro ha
        rcases List.mem_cons.mp ((he a).mpr (List.mem_cons_of_mem x ha)) with h | h
        · subst a
          exact False.elim (hnot t ht ha)
        · exact h
    · intro s hs t ht he
      rcases List.mem_map.mp ht with ⟨z, _, rfl⟩
      exact hnot s hs ((he x).mpr List.mem_cons_self)

/-- Every support contained in the input is represented in the normalized enumeration. -/
theorem support_representative_exists {α : Type} [DecidableEq α] (xs target : List α)
    (h : ∀ a, a ∈ target → a ∈ xs) :
    ∃ s ∈ positionalSubsets (supportNormalForm xs), SameSupport s target := by
  let p : α → Bool := fun a => decide (a ∈ target)
  refine ⟨(supportNormalForm xs).filter p, ?_, ?_⟩
  · exact (mem_positionalSubsets_iff_sublist _ _).mpr (List.filter_sublist _)
  · intro a
    simp only [List.mem_filter, p, decide_eq_true_eq, mem_supportNormalForm]
    exact ⟨fun ht => ht.2, fun ht => ⟨h a ht, ht⟩⟩

private theorem class_sum_zero {α : Type} [DecidableEq α] (ls : List (List α))
    (target : List α) (v : List α → Int)
    (h : ∀ s, s ∈ ls → ¬ SameSupport s target) :
    (ls.map (supportClassWeight target v)).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, supportClassWeight, ite_eq_right hx]
    have hs := ih (fun s hs => h s (List.mem_cons_of_mem x hs))
    -- The remaining map is definitionally the same masked summand.
    change 0 + (xs.map (supportClassWeight target v)).sum = 0
    rw [hs, Int.add_zero]

private theorem class_sum_unique {α : Type} [DecidableEq α] (ls : List (List α))
    (target : List α) (v : List α → Int)
    (hp : ls.Pairwise (fun s t => ¬ SameSupport s t))
    (s : List α) (hs : s ∈ ls) (he : SameSupport s target) :
    (ls.map (supportClassWeight target v)).sum = finiteWeight s v := by
  induction ls with
  | nil => simp at hs
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hs with h | h
    · subst x
      have hzero := class_sum_zero xs target v (fun t ht ht' =>
        hx t ht (fun a => (he a).trans (ht' a).symm))
      simp only [List.map_cons, List.sum_cons, supportClassWeight, ite_eq_left he]
      change finiteWeight s v + (xs.map (supportClassWeight target v)).sum = finiteWeight s v
      rw [hzero, Int.add_zero]
    · have hn : ¬ SameSupport x target := fun hh =>
        hx s h (fun a => (hh a).trans (he a).symm)
      have hit := ih hxs h
      simp only [List.map_cons, List.sum_cons, supportClassWeight, ite_eq_right hn]
      change 0 + (xs.map (supportClassWeight target v)).sum = finiteWeight s v
      rw [hit, Int.zero_add]

/-- The entire positional contribution from a contained support class is exactly
its one distinct-symbol Möbius coefficient. No duplicate coefficient is counted twice. -/
theorem support_class_exact {α : Type} [DecidableEq α] (xs target : List α)
    (v : List α → Int) (hv : SupportInvariant v)
    (h : ∀ a, a ∈ target → a ∈ xs) :
    positionalSum xs (supportClassWeight target v) = supportWeight target v := by
  rw [support_class_grouping xs target v hv]
  obtain ⟨s, hs, he⟩ := support_representative_exists xs target h
  have hnodup : s.Nodup :=
    ((mem_positionalSubsets_iff_sublist s _).mp hs).nodup (supportNormalForm_nodup xs)
  have hw := class_sum_unique _ target v
    (positionalSubsets_support_distinct _ (supportNormalForm_nodup xs)) s hs he
  unfold positionalSum
  rw [hw]
  apply finiteWeight_perm _ v hv.orderInvariant
  apply (List.perm_ext_iff_of_nodup hnodup (supportNormalForm_nodup target)).mpr
  intro a
  rw [mem_supportNormalForm]
  exact he a

/-- A class containing an absent symbol contributes exactly zero. -/
theorem support_class_absent {α : Type} [DecidableEq α] (xs target : List α)
    (v : List α → Int) (a : α) (ht : a ∈ target) (hx : a ∉ xs) :
    positionalSum xs (supportClassWeight target v) = 0 := by
  unfold positionalSum
  apply class_sum_zero
  intro s hs he
  exact hx ((mem_positionalSubsets_iff_sublist s xs).mp hs |>.subset ((he a).mpr ht))

end TokenLib
