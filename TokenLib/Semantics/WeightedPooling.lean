-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.PoolingComplex

/-!
# Weighted pooling: exact and approximate row deletion

Column maxima are fixed, e.g. certified externally or attained by retained
rows. Exposures are nonnegative integer weights; coefficients of a convex
combination are represented by nonnegative integers with positive total
mass, so the certificate exactly covers rational convex combinations.
The scaled error certificate uses integer arithmetic, without division
or rounding. Arbitrary real convex separation is outside this module.
-/

namespace TokenLib.WeightedPooling

/-- Exposure-weighted deficit. Projects may repeat intentionally. -/
def dot : List α → (α → Int) → (α → Int) → Int
  | [], _, _ => 0
  | j :: rest, e, d => e j * d j + dot rest e d

def weightedDeficit (projects : List α) (e m x : α → Int) : Int :=
  dot projects e (fun j => m j - x j)

theorem dot_add (projects : List α) (e a b : α → Int) :
    dot projects e (fun j => a j + b j) =
      dot projects e a + dot projects e b := by
  induction projects with
  | nil => rfl
  | cons j rest ih =>
    simp only [dot, Int.mul_add, ih]
    omega

theorem dot_scale (projects : List α) (e d : α → Int) (k : Int) :
    dot projects e (fun j => k * d j) = k * dot projects e d := by
  induction projects with
  | nil => simp [dot]
  | cons j rest ih =>
    simp only [dot, ih, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm (e j) k, Int.mul_assoc]

theorem dot_mono (projects : List α) (e a b : α → Int)
    (he : ∀ j ∈ projects, 0 ≤ e j) (hab : ∀ j ∈ projects, a j ≤ b j) :
    dot projects e a ≤ dot projects e b := by
  induction projects with
  | nil => simp [dot]
  | cons j rest ih =>
    have hj := Int.mul_le_mul_of_nonneg_left (hab j (by simp)) (he j (by simp))
    have ht := ih
      (fun i hi => he i (List.mem_cons_of_mem _ hi))
      (fun i hi => hab i (List.mem_cons_of_mem _ hi))
    simp only [dot]
    omega

theorem dot_zero (projects : List α) (e : α → Int) :
    dot projects e (fun _ => 0) = 0 := by
  induction projects with
  | nil => rfl
  | cons j rest ih => simp [dot, ih]

/-- Weighted version of the residual identity from PoolingComplex.lean. -/
theorem weightedDeficit_identity (projects : List α) (e m x : α → Int) :
    weightedDeficit projects e m x = dot projects e m - dot projects e x := by
  induction projects with
  | nil => rfl
  | cons j rest ih =>
    simp only [weightedDeficit, dot, Int.mul_sub] at ih ⊢
    omega

/-- Integer coefficient list, representing a rational convex combination
after division by its positive total mass. -/
def mass : List (ρ × Int) → Int
  | [] => 0
  | (_, w) :: rest => w + mass rest

def mix : List (ρ × Int) → (ρ → α → Int) → α → Int
  | [], _, _ => 0
  | (r,w) :: rest, d, j => w * d r j + mix rest d j

def mixedScore (projects : List α) (e : α → Int)
    (d : ρ → α → Int) : List (ρ × Int) → Int
  | [] => 0
  | (r,w) :: rest => w * dot projects e (d r) + mixedScore projects e d rest

theorem dot_mix (projects : List α) (e : α → Int) (d : ρ → α → Int)
    (coeff : List (ρ × Int)) :
    dot projects e (mix coeff d) = mixedScore projects e d coeff := by
  induction coeff with
  | nil => exact dot_zero projects e
  | cons p rest ih =>
    rcases p with ⟨r,w⟩
    change dot projects e (fun j => w * d r j + mix rest d j) =
      w * dot projects e (d r) + mixedScore projects e d rest
    rw [dot_add, dot_scale, ih]

theorem mass_nonnegative (coeff : List (ρ × Int))
    (hw : ∀ p ∈ coeff, 0 ≤ p.2) : 0 ≤ mass coeff := by
  induction coeff with
  | nil => simp [mass]
  | cons p rest ih =>
    rcases p with ⟨r,w⟩
    have h := hw (r,w) (by simp)
    have ht := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    simp only [mass]
    omega

/-- If best lower-bounds every retained score used in the combination,
its mass-scaled value lower-bounds the combination's score. -/
theorem mixedScore_lower (projects : List α) (e : α → Int) (d : ρ → α → Int)
    (coeff : List (ρ × Int)) (best : Int)
    (hw : ∀ p ∈ coeff, 0 ≤ p.2)
    (hb : ∀ p ∈ coeff, best ≤ dot projects e (d p.1)) :
    mass coeff * best ≤ mixedScore projects e d coeff := by
  induction coeff with
  | nil => simp [mass, mixedScore]
  | cons p rest ih =>
    rcases p with ⟨r,w⟩
    have he : 0 ≤ w := hw (r,w) (by simp)
    have hr : best ≤ dot projects e (d r) := hb (r,w) (by simp)
    have hp := Int.mul_le_mul_of_nonneg_left hr he
    have ht := ih
      (fun p hp => hw p (List.mem_cons_of_mem _ hp))
      (fun p hp => hb p (List.mem_cons_of_mem _ hp))
    change (w + mass rest) * best ≤
      w * dot projects e (d r) + mixedScore projects e d rest
    rw [Int.add_mul]
    omega

/-- A finite nonempty retained collection has an attaining weighted optimum. -/
def IsMinimum (rows : List ρ) (score : ρ → Int) (best : Int) : Prop :=
  (∃ r ∈ rows, score r = best) ∧ ∀ r ∈ rows, best ≤ score r

theorem minimum_exists {ρ : Type} (rows : List ρ) (hne : rows ≠ []) (score : ρ → Int) :
    ∃ best, IsMinimum rows score best := by
  obtain ⟨r, hr, hm⟩ := TokenLib.PoolingComplex.exists_max_row rows hne (fun r => -score r)
  refine ⟨score r, ⟨r, hr, rfl⟩, ?_⟩
  intro t ht
  have h := hm t ht
  change -score t ≤ -score r at h
  omega

/-- Adding one row changes the minimum to the smaller of the old optimum
and the new row score. -/
theorem minimum_cons {rows : List ρ} {score : ρ → Int}
    {best : Int} (h : IsMinimum rows score best) (r : ρ) :
    IsMinimum (r :: rows) score (min best (score r)) := by
  have ⟨⟨t, ht, heq⟩, hl⟩ := h
  constructor
  · by_cases hbr : best ≤ score r
    · exact ⟨t, List.mem_cons_of_mem _ ht, by rw [Int.min_eq_left hbr, heq]⟩
    · exact ⟨r, by simp, by rw [Int.min_eq_right (by omega)]⟩
  · intro t ht
    rcases List.mem_cons.mp ht with ht | ht
    · subst t
      exact Int.min_le_right _ _
    · exact Int.le_trans (Int.min_le_left _ _) (hl t ht)

/-- Scaled coordinatewise dominance by a nonnegative retained mixture gives
the exact scalar bound for every nonnegative exposure.

The vector eps is in the same scaled units as mass times omitted deficit.
No division is needed for checking the certificate. -/
theorem weighted_deletion_scaled {rows : List ρ} {projects : List α}
    {e : α → Int} {d : ρ → α → Int} {coeff : List (ρ × Int)}
    {best : Int} (omitRow : ρ) (eps : α → Int)
    (hbest : IsMinimum rows (fun r => dot projects e (d r)) best)
    (he : ∀ j ∈ projects, 0 ≤ e j)
    (hw : ∀ p ∈ coeff, 0 ≤ p.2)
    (hret : ∀ p ∈ coeff, p.1 ∈ rows)
    (hdom : ∀ j ∈ projects, mix coeff d j ≤ mass coeff * d omitRow j + eps j) :
    mass coeff * best ≤ mass coeff * dot projects e (d omitRow) +
      dot projects e eps := by
  have hlo := mixedScore_lower projects e d coeff best hw
    (fun p hp => hbest.2 p.1 (hret p hp))
  have hup := dot_mono projects e (mix coeff d)
    (fun j => mass coeff * d omitRow j + eps j) he hdom
  rw [dot_mix, dot_add, dot_scale] at hup
  omega

/-- Approximate certificate: the old (retained-only) optimum exceeds the
new optimum by at most the exposure-weighted error divided by mass.
This division-free inequality remains exact for signed row entries. -/
theorem weighted_deletion_error_bound {rows : List ρ} {projects : List α}
    {e : α → Int} {d : ρ → α → Int} {coeff : List (ρ × Int)}
    {best : Int} (omitRow : ρ) (eps : α → Int)
    (hbest : IsMinimum rows (fun r => dot projects e (d r)) best)
    (he : ∀ j ∈ projects, 0 ≤ e j)
    (hw : ∀ p ∈ coeff, 0 ≤ p.2)
    (hret : ∀ p ∈ coeff, p.1 ∈ rows)
    (heps : ∀ j ∈ projects, 0 ≤ eps j)
    (hdom : ∀ j ∈ projects, mix coeff d j ≤ mass coeff * d omitRow j + eps j) :
    mass coeff * (best - min best (dot projects e (d omitRow))) ≤ dot projects e eps := by
  have h := weighted_deletion_scaled omitRow eps hbest he hw hret hdom
  have he0 := dot_mono projects e (fun _ => 0) eps he heps
  rw [dot_zero] at he0
  by_cases hle : best ≤ dot projects e (d omitRow)
  · rw [Int.min_eq_left hle, Int.sub_self, Int.mul_zero]
    exact he0
  · rw [Int.min_eq_right (by omega), Int.mul_sub]
    omega

/-- Uniform bound under a total exposure budget. A uniform scaled per-column
error eps costs at most eps times exposure budget B. -/
theorem weighted_deletion_uniform {rows : List ρ} {projects : List α}
    {e : α → Int} {d : ρ → α → Int} {coeff : List (ρ × Int)}
    {best : Int} (omitRow : ρ) (eps B : Int)
    (hbest : IsMinimum rows (fun r => dot projects e (d r)) best)
    (he : ∀ j ∈ projects, 0 ≤ e j)
    (hw : ∀ p ∈ coeff, 0 ≤ p.2)
    (hret : ∀ p ∈ coeff, p.1 ∈ rows)
    (heps : 0 ≤ eps)
    (hbudget : dot projects e (fun _ => 1) ≤ B)
    (hdom : ∀ j ∈ projects, mix coeff d j ≤ mass coeff * d omitRow j + eps) :
    mass coeff * (best - min best (dot projects e (d omitRow))) ≤ eps * B := by
  have h := weighted_deletion_error_bound omitRow (fun _ => eps)
    hbest he hw hret (fun _ _ => heps) hdom
  have hc : dot projects e (fun _ => eps) = eps * dot projects e (fun _ => 1) := by
    simpa only [Int.mul_one] using (dot_scale projects e (fun _ => 1) eps)
  rw [hc] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left hbudget heps)

/-- For positive mass and zero error, deletion is exactly lossless for all
nonnegative exposures. The same retained optimum is attained. -/
theorem weighted_deletion_exact {rows : List ρ} {projects : List α}
    {e : α → Int} {d : ρ → α → Int} {coeff : List (ρ × Int)}
    {best : Int} (omitRow : ρ)
    (hbest : IsMinimum rows (fun r => dot projects e (d r)) best)
    (he : ∀ j ∈ projects, 0 ≤ e j)
    (hw : ∀ p ∈ coeff, 0 ≤ p.2)
    (hret : ∀ p ∈ coeff, p.1 ∈ rows)
    (hpos : 0 < mass coeff)
    (hdom : ∀ j ∈ projects, mix coeff d j ≤ mass coeff * d omitRow j) :
    IsMinimum (omitRow :: rows) (fun r => dot projects e (d r)) best := by
  have h := weighted_deletion_scaled omitRow (fun _ => 0) hbest he hw hret
    (fun j hj => by simpa using hdom j hj)
  rw [dot_zero, Int.add_zero] at h
  have hle : best ≤ dot projects e (d omitRow) := by
    by_cases ht : best ≤ dot projects e (d omitRow)
    · exact ht
    · have hs : dot projects e (d omitRow) < best := by omega
      have hm := Int.mul_lt_mul_of_pos_left hs hpos
      omega
  simpa only [Int.min_eq_left hle] using
    (minimum_cons hbest omitRow)

/-- Two Boolean columns: both systems have exactly the same four unweighted
coalition gaps, yet different positive-exposure optima. Maxima fixed at (2,3).
Old deficit rows (0,3),(2,0); new optional row (1,1). -/
def oldPairGap (e₁ e₂ : Int) : Int := min (3*e₂) (2*e₁)

def newPairGap (e₁ e₂ : Int) : Int := min (oldPairGap e₁ e₂) (e₁+e₂)

theorem boolean_coalitions_indistinguishable :
    ∀ a b : Bool, oldPairGap (if a then 1 else 0) (if b then 1 else 0) =
      newPairGap (if a then 1 else 0) (if b then 1 else 0) := by
  intro a b
  cases a <;> cases b <;> decide

theorem weighted_exposure_distinguishes :
    oldPairGap 3 2 = 6 ∧ newPairGap 3 2 = 5 := by decide

end TokenLib.WeightedPooling
