/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.InteractionAudit

/-!
# Lossless relabeling and merging

A map can merge symbols without losing a given ordered valuation precisely when
every merged pair is interchangeable in every two-sided context. The same map
then also preserves the complete positional coefficient table, and conversely.
Injectivity additionally transports the last-occurrence support convention.
-/

namespace TokenLib.Transport

variable {α β : Type}

/-- Evaluate a list after relabeling each occurrence, in order. -/
def pull (f : α → β) (v : List β → Int) : List α → Int :=
  fun xs => v (xs.map f)

/-- Positional transport permits collisions, provided the valuation is pulled back. -/
theorem finiteWeight_pull (f : α → β) (v : List β → Int) (xs : List α) :
    finiteWeight xs (pull f v) = finiteWeight (xs.map f) v := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih (directionalDifference (f x) v)

/-- A proposed target valuation passes the full value audit iff it passes the
full interaction audit, including the empty coefficient. -/
theorem transfer_iff (f : α → β) (u : List α → Int) (v : List β → Int) :
    (∀ xs, u xs = v (xs.map f)) ↔
      ∀ xs, finiteWeight xs u = finiteWeight (xs.map f) v := by
  constructor
  · intro h
    have hu : u = pull f v := funext h
    rw [hu]
    exact fun xs => finiteWeight_pull f v xs
  · intro h xs
    have hc : ∀ ys, finiteWeight ys u = finiteWeight ys (pull f v) :=
      fun ys => (h ys).trans (finiteWeight_pull f v ys).symm
    exact (reconstruct_positional xs u).symm.trans
      ((reconstruction_audit_iff (pull f v) (fun ys => finiteWeight ys u)).mpr hc xs)

/-- A statistic can be recovered from the reported list alone. -/
def Lossless (f : α → β) (u : List α → Int) : Prop :=
  ∀ xs ys, xs.map f = ys.map f → u xs = u ys

/-- The decoder need only be correct on the image. Choose zero elsewhere. -/
theorem lossless_iff_decoder (f : α → β) (u : List α → Int) :
    Lossless f u ↔ ∃ v : List β → Int, ∀ xs, u xs = v (xs.map f) := by
  constructor
  · intro hu
    classical
    let v (ys : List β) : Int :=
      if h : ∃ xs : List α, xs.map f = ys then u (Classical.choose h) else 0
    refine ⟨v, ?_⟩
    intro xs
    have h : ∃ zs : List α, zs.map f = xs.map f := ⟨xs, rfl⟩
    unfold v
    rw [dite_eq_left h]
    exact hu xs (Classical.choose h) (Classical.choose_spec h).symm
  · rintro ⟨v, h⟩ xs ys he
    rw [h xs, h ys, he]

/-- All collisions must be harmless under arbitrary prefixes and suffixes.
Replacing the entries one at a time proves sufficiency. -/
theorem lossless_iff_contexts (f : α → β) (u : List α → Int) :
    Lossless f u ↔ ∀ x y, f x = f y → ∀ pre post : List α,
      u (pre ++ x :: post) = u (pre ++ y :: post) := by
  constructor
  · intro h x y he pre post
    apply h
    simp only [List.map_append, List.map_cons, he]
  · intro h
    suffices aux : ∀ xs ys : List α, xs.map f = ys.map f →
        ∀ pre : List α, u (pre ++ xs) = u (pre ++ ys) from
      fun xs ys he => aux xs ys he []
    intro xs
    induction xs with
    | nil =>
      intro ys he pre
      cases ys with
      | nil => rfl
      | cons y ys => cases he
    | cons x xs ih =>
      intro ys he pre
      cases ys with
      | nil => cases he
      | cons y ys =>
        have hc : f x :: xs.map f = f y :: ys.map f := he
        obtain ⟨hxy, ht⟩ := List.cons.inj hc
        apply (h x y hxy pre xs).trans
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ih ys ht (pre ++ [y])

/-- Even for many-to-one maps, losslessness is invariant under the positional
Möbius transform. The reverse direction constructs a decoder by reconstruction. -/
theorem lossless_iff_interactions (f : α → β) (u : List α → Int) :
    Lossless f u ↔ Lossless f (fun xs => finiteWeight xs u) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (lossless_iff_decoder f u).mp h
    exact (lossless_iff_decoder f _).mpr
      ⟨fun ys => finiteWeight ys v, (transfer_iff f u v).mp hv⟩
  · intro h
    obtain ⟨w, hw⟩ := (lossless_iff_decoder f (fun xs => finiteWeight xs u)).mp h
    apply (lossless_iff_decoder f u).mpr
    refine ⟨valuationFromInteractions w, (transfer_iff f u _).mpr ?_⟩
    intro xs
    rw [finiteWeight_fromInteractions]
    exact hw xs

/-- Injective relabeling preserves the induced order of last occurrences. -/
theorem normalForm_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) (xs : List α) :
    supportNormalForm (xs.map f) = (supportNormalForm xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm : f x ∈ xs.map f ↔ x ∈ xs := by
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := List.mem_map.mp h
        exact (hf y x he) ▸ hy
      · exact fun h => List.mem_map.mpr ⟨x, h, rfl⟩
    by_cases hx : x ∈ xs
    · simp only [List.map_cons, supportNormalForm, ite_eq_left hx, ite_eq_left (hm.mpr hx), ih]
    · have hn : f x ∉ xs.map f := fun h => hx (hm.mp h)
      simp only [List.map_cons, supportNormalForm, ite_eq_right hx, ite_eq_right hn, ih]

theorem supportWeight_pull [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) (v : List β → Int) (xs : List α) :
    supportWeight xs (pull f v) = supportWeight (xs.map f) v := by
  unfold supportWeight
  rw [normalForm_map f hf, finiteWeight_pull]

/-- A bijection suffices. Only the left inverse is needed on reported lists. -/
theorem inverse_transport [DecidableEq α] [DecidableEq β] (f : α → β) (g : β → α)
    (hg : ∀ x, g (f x) = x) (u : List α → Int) (xs : List α) :
    finiteWeight (xs.map f) (pull g u) = finiteWeight xs u ∧
      supportWeight (xs.map f) (pull g u) = supportWeight xs u := by
  have hf : ∀ x y, f x = f y → x = y :=
    fun x y he => (hg x).symm.trans ((congrArg g he).trans (hg y))
  have hu : pull f (pull g u) = u := by
    funext ys
    have he : (ys.map f).map g = ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.map_cons, hg, ih]
    exact congrArg u he
  constructor
  · rw [← finiteWeight_pull f, hu]
  · rw [← supportWeight_pull f hf, hu]

/-- Transport the role identities and retain the supplied role valuation. -/
def relabel (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (c : TripleContext α) : TripleContext β where
  first := f c.first
  second := f c.second
  third := f c.third
  distinct := ⟨fun h => c.distinct.1 (hf _ _ h),
    fun h => c.distinct.2.1 (hf _ _ h), fun h => c.distinct.2.2 (hf _ _ h)⟩
  value := c.value
  target := c.target

theorem check_relabel (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (c : TripleContext α) :
    (trilockToken β).check (relabel f hf c) = true ↔ Trilock c.value c.target :=
  checkTrilock_iff c.value c.target

end TokenLib.Transport
