-- SPDX-License-Identifier: 0BSD
import Std

/-!
# Zero pooling gap as a simplicial complex

A finite list of scenarios determines the faces on which one scenario
simultaneously attains every column maximum. Conversely every finite
downward-closed complex is realized by its facets. The binary realization
counts missed projects exactly. No tokenizer, glyph, Unicode assignment,
or source-dependent notation is defined here.
-/

namespace TokenLib.PoolingComplex

abbrev Face (α : Type) := α → Prop

def Subface (S F : Face α) : Prop := ∀ j, S j → F j

theorem subface_refl (S : Face α) : Subface S S := fun _ h => h

theorem subface_trans {S F G : Face α} :
    Subface S F → Subface F G → Subface S G := fun h k j hj => k j (h j hj)

theorem subface_antisymm {S F : Face α} (h : Subface S F)
    (k : Subface F S) : S = F := by
  funext j
  exact propext ⟨h j, k j⟩

def Covered (rows : List (Face α)) (S : Face α) : Prop :=
  ∃ F ∈ rows, Subface S F

theorem covered_downward {rows : List (Face α)} {S F : Face α}
    (h : Covered rows F) (hSF : Subface S F) : Covered rows S := by
  obtain ⟨R, hR, hFR⟩ := h
  exact ⟨R, hR, subface_trans hSF hFR⟩

def Maximal (C : Face α → Prop) (F : Face α) : Prop :=
  C F ∧ ∀ G, C G → Subface F G → G = F

/-- Finite maximal extension, with no decidability requirement on the faces. -/
theorem maximal_extension_list (rows : List (Face α)) (S : Face α) :
    ∃ F, (F = S ∨ F ∈ rows) ∧ Subface S F ∧
      ∀ G ∈ rows, Subface F G → Subface G F := by
  classical
  induction rows generalizing S with
  | nil => exact ⟨S, Or.inl rfl, subface_refl S, by simp⟩
  | cons H rest ih =>
    by_cases h : Subface S H
    · obtain ⟨F, hF, hHF, hmax⟩ := ih H
      refine ⟨F, Or.inr ?_, subface_trans h hHF, ?_⟩
      · rcases hF with hF | hF
        · subst F; simp
        · exact List.mem_cons_of_mem _ hF
      · intro G hG hFG
        rcases List.mem_cons.mp hG with hG | hG
        · subst G; exact hHF
        · exact hmax G hG hFG
    · obtain ⟨F, hF, hSF, hmax⟩ := ih S
      refine ⟨F, ?_, hSF, ?_⟩
      · rcases hF with hF | hF
        · exact Or.inl hF
        · exact Or.inr (List.mem_cons_of_mem _ hF)
      · intro G hG hFG
        rcases List.mem_cons.mp hG with hG | hG
        · subst G
          exact False.elim (h (subface_trans hSF hFG))
        · exact hmax G hG hFG

theorem exists_maximal_of_finite_list {faces : List (Face α)}
    {S : Face α} (hS : S ∈ faces) :
    ∃ F, Maximal (fun G => G ∈ faces) F ∧ Subface S F := by
  obtain ⟨F, hF, hSF, hmax⟩ := maximal_extension_list faces S
  have hm : F ∈ faces := by
    rcases hF with hF | hF
    · simpa [hF] using hS
    · exact hF
  refine ⟨F, ⟨hm, ?_⟩, hSF⟩
  intro G hG hFG
  exact subface_antisymm (hmax G hG hFG) hFG

/-- An enumerated maximal-face family realizes the entire downward-closed
family, not merely its maximal members. -/
theorem facets_realize {C : Face α → Prop} {facets : List (Face α)}
    (down : ∀ ⦃S F⦄, C F → Subface S F → C S)
    (extend : ∀ S, C S → ∃ F, Maximal C F ∧ Subface S F)
    (hfacets : ∀ F, F ∈ facets ↔ Maximal C F) (S : Face α) :
    C S ↔ Covered facets S := by
  constructor
  · intro hS
    obtain ⟨F, hF, hSF⟩ := extend S hS
    exact ⟨F, (hfacets F).mpr hF, hSF⟩
  · rintro ⟨F, hF, hSF⟩
    exact down ((hfacets F).mp hF).1 hSF

/-- Necessity: every maximal face is exactly one scenario's max-set.
It cannot be strict subset of a different scenario's max-set. -/
theorem maximal_face_must_be_row {C : Face α → Prop}
    {rows : List (Face α)} (rep : ∀ S, C S ↔ Covered rows S)
    {F : Face α} (hF : Maximal C F) : F ∈ rows := by
  obtain ⟨G, hG, hFG⟩ := (rep F).mp hF.1
  have hCG : C G := (rep G).mpr ⟨G, hG, subface_refl G⟩
  have heq := hF.2 G hCG hFG
  simpa [heq] using hG

/-- Each project is covered by at least one scenario when all singletons
are faces. -/
theorem singleton_attained {C : Face α → Prop}
    {rows : List (Face α)} (rep : ∀ S, C S ↔ Covered rows S)
    (h : ∀ j : α, C (fun a => a = j)) (j : α) :
    ∃ F ∈ rows, F j := by
  obtain ⟨F, hF, hsub⟩ := (rep (fun a => a = j)).mp (h j)
  exact ⟨F, hF, hsub j rfl⟩

/-- Sum of row entries over a chosen list of projects. For a genuine set,
use a duplicate-free project list. No silent deduplication. -/
def total (projects : List α) (x : α → Int) : Int :=
  (projects.map x).sum

def deficit (projects : List α) (m x : α → Int) : Int :=
  total projects (fun j => m j - x j)

theorem deficit_identity (projects : List α) (m x : α → Int) :
    deficit projects m x = total projects m - total projects x := by
  induction projects with
  | nil => simp [deficit, total]
  | cons j rest ih =>
    simp only [deficit, total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem deficit_nonnegative (projects : List α) (m x : α → Int)
    (upper : ∀ j ∈ projects, x j ≤ m j) : 0 ≤ deficit projects m x := by
  induction projects with
  | nil => simp [deficit, total]
  | cons j rest ih =>
    have hj := upper j (by simp)
    have ht := ih (fun i hi => upper i (List.mem_cons_of_mem _ hi))
    simp only [deficit, total, List.map_cons, List.sum_cons] at ht ⊢
    omega

theorem deficit_zero_iff (projects : List α) (m x : α → Int)
    (upper : ∀ j ∈ projects, x j ≤ m j) :
    deficit projects m x = 0 ↔ ∀ j ∈ projects, x j = m j := by
  induction projects with
  | nil => simp [deficit, total]
  | cons j rest ih =>
    have hu := upper j (by simp)
    have hr : ∀ i ∈ rest, x i ≤ m i :=
      fun i hi => upper i (List.mem_cons_of_mem _ hi)
    have hn := deficit_nonnegative rest m x hr
    constructor
    · intro hz
      have hz' : m j - x j + deficit rest m x = 0 := by
        simpa [deficit, total] using hz
      have heq : x j = m j := by omega
      have hrest : deficit rest m x = 0 := by omega
      intro i hi
      rcases List.mem_cons.mp hi with hi | hi
      · simpa [hi] using heq
      · exact (ih hr).mp hrest i hi
    · intro hz
      have heq := hz j (by simp)
      have hrest := (ih hr).mpr (fun i hi => hz i (List.mem_cons_of_mem _ hi))
      have hsum : m j - x j + deficit rest m x = 0 := by omega
      simpa [deficit, total] using hsum

/-- Maximum of a nonempty finite scenario list is attained. -/
theorem exists_max_row {ρ : Type} (rows : List ρ) (hne : rows ≠ [])
    (f : ρ → Int) : ∃ r ∈ rows, ∀ s ∈ rows, f s ≤ f r := by
  induction rows with
  | nil => exact False.elim (hne rfl)
  | cons r rest ih =>
    by_cases he : rest = []
    · subst rest; exact ⟨r, by simp, by simp⟩
    · obtain ⟨t, ht, hmax⟩ := ih he
      by_cases hrt : f r ≤ f t
      · refine ⟨t, List.mem_cons_of_mem _ ht, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · simpa [hs] using hrt
        · exact hmax s hs
      · refine ⟨r, by simp, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with hs | hs
        · simp [hs]
        · have h := hmax s hs; omega

/-- Gap attained by a row of largest pooled score. -/
def IsGap {ρ : Type} (rows : List ρ) (projects : List α)
    (matrix : ρ → α → Int) (m : α → Int) (g : Int) : Prop :=
  ∃ r ∈ rows, (∀ s ∈ rows, total projects (matrix s) ≤ total projects (matrix r)) ∧
    g = total projects m - total projects (matrix r)

/-- Exact residual minimization identity, including attainment. -/
theorem gap_is_minimum_deficit {ρ : Type} (rows : List ρ) (projects : List α)
    (matrix : ρ → α → Int) (m : α → Int) (g : Int) :
    IsGap rows projects matrix m g ↔
      (∃ r ∈ rows, g = deficit projects m (matrix r)) ∧
        ∀ s ∈ rows, g ≤ deficit projects m (matrix s) := by
  constructor
  · rintro ⟨r, hr, hmax, hg⟩
    refine ⟨⟨r, hr, ?_⟩, ?_⟩
    · rw [deficit_identity]; exact hg
    · intro s hs
      rw [deficit_identity, hg]
      have h := hmax s hs
      omega
  · rintro ⟨⟨r, hr, hg⟩, hmin⟩
    refine ⟨r, hr, ?_, ?_⟩
    · intro s hs
      have h := hmin s hs
      rw [hg, deficit_identity, deficit_identity] at h
      omega
    · rw [deficit_identity] at hg
      exact hg

theorem gap_exists {ρ : Type} (rows : List ρ) (hne : rows ≠ [])
    (projects : List α) (matrix : ρ → α → Int) (m : α → Int) :
    ∃ g, IsGap rows projects matrix m g := by
  obtain ⟨r, hr, hmax⟩ := exists_max_row rows hne (fun s => total projects (matrix s))
  exact ⟨_, r, hr, hmax, rfl⟩

theorem gap_zero_iff_common_maximum {ρ : Type} {rows : List ρ}
    {projects : List α} {matrix : ρ → α → Int} {m : α → Int} {g : Int}
    (upper : ∀ r ∈ rows, ∀ j ∈ projects, matrix r j ≤ m j)
    (hg : IsGap rows projects matrix m g) :
    g = 0 ↔ ∃ r ∈ rows, ∀ j ∈ projects, matrix r j = m j := by
  obtain ⟨⟨r, hr, hrg⟩, hmin⟩ :=
    (gap_is_minimum_deficit rows projects matrix m g).mp hg
  constructor
  · intro hz
    refine ⟨r, hr, (deficit_zero_iff projects m (matrix r) (upper r hr)).mp ?_⟩
    omega
  · rintro ⟨s, hs, hcommon⟩
    have hzero := (deficit_zero_iff projects m (matrix s) (upper s hs)).mpr hcommon
    have hle := hmin s hs
    have hn := deficit_nonnegative projects m (matrix r) (upper r hr)
    omega

noncomputable def binaryEntry (F : Face α) (j : α) : Int := by
  classical
  exact if F j then 1 else 0

theorem binaryEntry_eq_one_iff (F : Face α) (j : α) :
    binaryEntry F j = 1 ↔ F j := by
  classical
  by_cases h : F j <;> simp [binaryEntry, h]

theorem binaryEntry_le_one (F : Face α) (j : α) :
    binaryEntry F j ≤ 1 := by
  classical
  by_cases h : F j <;> simp [binaryEntry, h]

/-- Incidence mass, with exact list multiplicity semantics. -/
noncomputable def hitCount (projects : List α) (F : Face α) : Int :=
  total projects (binaryEntry F)

theorem total_ones (projects : List α) : total projects (fun _ => 1) = projects.length := by
  induction projects with
  | nil => simp [total]
  | cons j rest ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- Binary facet realization has gap |S| minus the greatest |S∩F|.
The maximal hit count is certified by the supplied attaining facet. -/
theorem binary_gap_exact {rows : List (Face α)} {projects : List α}
    {g : Int} (hg : IsGap rows projects binaryEntry (fun _ => 1) g) :
    ∃ F ∈ rows, (∀ G ∈ rows, hitCount projects G ≤ hitCount projects F) ∧
      g = (projects.length : Int) - hitCount projects F := by
  obtain ⟨F, hF, hmax, heq⟩ := hg
  exact ⟨F, hF, hmax, by simpa [hitCount, total_ones] using heq⟩

theorem binary_gap_zero_iff_covered {rows : List (Face α)}
    {projects : List α} {g : Int}
    (hg : IsGap rows projects binaryEntry (fun _ => 1) g) :
    g = 0 ↔ Covered rows (fun j => j ∈ projects) := by
  rw [gap_zero_iff_common_maximum
    (fun F _ j _ => binaryEntry_le_one F j) hg]
  constructor
  · rintro ⟨F, hF, hall⟩
    exact ⟨F, hF, fun j hj => (binaryEntry_eq_one_iff F j).mp (hall j hj)⟩
  · rintro ⟨F, hF, hsub⟩
    exact ⟨F, hF, fun j hj => (binaryEntry_eq_one_iff F j).mpr (hsub j hj)⟩

/-- The boundary of a simplex consists of every proper face. -/
def Boundary (S : Face α) : Prop := ∃ j, ¬ S j

def omitProject (j : α) : Face α := fun i => i ≠ j

theorem boundary_facet (j : α) : Maximal Boundary (omitProject j) := by
  refine ⟨⟨j, by simp [omitProject]⟩, ?_⟩
  rintro G ⟨k, hk⟩ hsub
  have hkj : k = j := by
    classical
    by_cases heq : k = j
    · exact heq
    · exact False.elim (hk (hsub k heq))
  subst k
  apply subface_antisymm
  · intro i hi heq
    subst i
    exact hk hi
  · exact hsub

theorem omit_injective {a b : α} (heq : omitProject a = omitProject b) : a = b := by
  classical
  by_cases hab : a = b
  · exact hab
  · have hb : omitProject b a := hab
    rw [← heq] at hb
    exact False.elim (hb rfl)

/-- A full enumeration of projects realizes exactly the simplex boundary,
so all proper subcoalitions have zero gap and the whole set does not. -/
theorem boundary_realized (projects : List α)
    (complete : ∀ j, j ∈ projects) (S : Face α) :
    Boundary S ↔ Covered (projects.map omitProject) S := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨omitProject j, List.mem_map.mpr ⟨j, complete j, rfl⟩, ?_⟩
    intro i hi heq
    subst i
    exact hj hi
  · rintro ⟨F, hF, hSF⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hF
    exact ⟨j, fun hj => hSF j hj rfl⟩

/-- The number of distinct facets lower-bounds the number of rows in every
representation, with duplicate rows counting as separate scenarios. -/
theorem facet_count_lower_bound {C : Face α → Prop}
    {facets rows : List (Face α)}
    (hnd : facets.Nodup) (hfacets : ∀ F ∈ facets, Maximal C F)
    (rep : ∀ S, C S ↔ Covered rows S) :
    facets.length ≤ rows.length := by
  apply List.Nodup.length_le_of_subset hnd
  intro F hF
  exact maximal_face_must_be_row rep (hfacets F hF)

/-- An arbitrary finite face family can enumerate its maximal members.
Input list identity is explicit; no equality decision on predicates is executable. -/
noncomputable def facetList (faces : List (Face α)) : List (Face α) := by
  classical
  exact faces.filter fun F => decide (Maximal (fun G => G ∈ faces) F)

theorem mem_facetList_iff (faces : List (Face α)) (F : Face α) :
    F ∈ facetList faces ↔ Maximal (fun G => G ∈ faces) F := by
  classical
  simp only [facetList, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem facetList_nodup {faces : List (Face α)} (h : faces.Nodup) :
    (facetList faces).Nodup := by
  classical
  unfold facetList
  exact List.Nodup.sublist List.filter_sublist h

theorem finite_complex_realized {faces : List (Face α)}
    (down : ∀ ⦃S F⦄, F ∈ faces → Subface S F → S ∈ faces)
    (S : Face α) :
    S ∈ faces ↔ Covered (facetList faces) S :=
  facets_realize down (fun _ h => exists_maximal_of_finite_list h)
    (mem_facetList_iff faces) S

/-- Sharpness: the facet rows themselves realize the family and no smaller
row list can do so. The input is a finite enumeration of all faces,
not merely a list of project vertices. -/
theorem finite_complex_minimum_scenarios {faces : List (Face α)}
    (hnd : faces.Nodup)
    (down : ∀ ⦃S F⦄, F ∈ faces → Subface S F → S ∈ faces) :
    (∀ S, S ∈ faces ↔ Covered (facetList faces) S) ∧
      ∀ rows : List (Face α), (∀ S, S ∈ faces ↔ Covered rows S) →
        (facetList faces).length ≤ rows.length := by
  refine ⟨finite_complex_realized down, ?_⟩
  intro rows h
  exact facet_count_lower_bound (facetList_nodup hnd)
    (fun F hF => (mem_facetList_iff faces F).mp hF) h

/-- A realization by an arbitrary integer matrix must contain at least
one distinct original scenario per facet, not only one abstract row-set. -/
theorem matrix_scenario_count_lower_bound {ρ : Type}
    {C : Face α → Prop} {facets : List (Face α)} {rows : List ρ}
    {matrix : ρ → α → Int} {m : α → Int}
    (hnd : facets.Nodup) (hfacets : ∀ F ∈ facets, Maximal C F)
    (rep : ∀ S, C S ↔ Covered (rows.map fun r j => matrix r j = m j) S) :
    facets.length ≤ rows.length := by
  have h := facet_count_lower_bound hnd hfacets rep
  simpa using h

theorem boundary_rows_nodup {projects : List α} (h : projects.Nodup) :
    (projects.map omitProject).Nodup := by
  induction projects with
  | nil => simp
  | cons j rest ih =>
    have hn := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hj
    obtain ⟨k, hk, heq⟩ := List.mem_map.mp hj
    have hkj := omit_injective heq
    subst k
    exact hn.1 hk

/-- Genuinely n-way positive gap (the simplex boundary) requires at least
n scenarios, and the n rows each missing one project attain that number. -/
theorem pure_synergy_minimum_scenarios (projects : List α)
    (hnd : projects.Nodup) (complete : ∀ j, j ∈ projects) :
    (∀ S, Boundary S ↔ Covered (projects.map omitProject) S) ∧
      ∀ rows : List (Face α), (∀ S, Boundary S ↔ Covered rows S) →
        projects.length ≤ rows.length := by
  refine ⟨boundary_realized projects complete, ?_⟩
  intro rows h
  have hm := facet_count_lower_bound (boundary_rows_nodup hnd)
    (fun F hF => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hF
      exact boundary_facet j) h
  simpa using hm

end TokenLib.PoolingComplex
