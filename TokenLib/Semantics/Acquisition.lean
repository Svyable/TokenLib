/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.Sparse

/-!
# The exact power of adaptive coefficient queries

A deterministic decision tree can select any next coefficient using the answers
so far. At a leaf it returns estimates for an entire family of lists. A trace
constraint can encode prices, order, availability, or a count limit.

With an independent interval per key, every worst-case guarantee has a fixed
query plan. Follow the lower endpoint table, then change every unqueried key
to its upper endpoint. The transcript is identical. The two totals force a
width bound for every requested list, and midpoints meet all those bounds.
-/

namespace TokenLib.Acquisition

open Sparse

variable {α : Type}

/-- Well-founded trees permit early stopping, repeated keys and signed replies. -/
inductive Policy (α : Type) where
  | done (estimates : Table α)
  | ask (key : List α) (next : Int → Policy α)

def answers (w : Table α) : Policy α → Table α
  | .done z => z
  | .ask k next => answers w (next (w k))

def traceKeys (w : Table α) : Policy α → List (List α)
  | .done _ => []
  | .ask k next => k :: traceKeys w (next (w k))

/-- Agreement is needed only along the first run, even for a branching policy. -/
theorem indistinguishable (w u : Table α) (p : Policy α)
    (h : ∀ k ∈ traceKeys w p, w k = u k) :
    answers w p = answers u p ∧ traceKeys w p = traceKeys u p := by
  induction p with
  | done z => exact ⟨rfl, rfl⟩
  | ask k next ih =>
    have hk : w k = u k := h k List.mem_cons_self
    have step := ih (w k) (fun s hs => h s (List.mem_cons_of_mem k hs))
    simp only [answers, traceKeys, ← hk, step.1, step.2]
    exact ⟨trivial, trivial⟩

def Box (lo hi w : Table α) : Prop :=
  ∀ s, lo s ≤ w s ∧ w s ≤ hi s

/-- Every table in the uncertainty model is the coefficient oracle of an
actual ordered list valuation. -/
theorem realized (w : Table α) :
    ∃ v : Table α, (∀ s, finiteWeight s v = w s) ∧
      ∀ xs, v xs = positionalSum xs w :=
  ⟨valuationFromInteractions w, fun s => finiteWeight_fromInteractions s w, fun _ => rfl⟩

/-- A simultaneous worst-case specification. The constraint concerns the
chosen sequence of keys, not the numeric replies. -/
def Reliable (lo hi : Table α) (allowed : List (List α) → Prop)
    (requests : List α → Prop) (tol : Table α) (p : Policy α) : Prop :=
  ∀ w, Box lo hi w → allowed (traceKeys w p) ∧
    ∀ xs, requests xs →
      answers w p xs - tol xs ≤ positionalSum xs w ∧
      positionalSum xs w ≤ answers w p xs + tol xs

variable [DecidableEq α]

/-- Read keys in a fixed order and supply a zero-filled table to a decoder. -/
def survey : List (List α) → (Table α → Table α) → Policy α
  | [], decode => .done (decode (fun _ => 0))
  | k :: ks, decode => .ask k fun a =>
      survey ks (fun w => decode (fun s => if s = k then a else w s))

theorem survey_trace (ks : List (List α)) (decode : Table α → Table α) (w : Table α) :
    traceKeys w (survey ks decode) = ks := by
  induction ks generalizing decode with
  | nil => rfl
  | cons k ks ih => rw [survey, traceKeys, ih]

def seen (ks : List (List α)) (s : List α) : Bool := decide (s ∈ ks)

theorem survey_answers (ks : List (List α)) (decode : Table α → Table α) (w : Table α) :
    answers w (survey ks decode) = decode (retain (seen ks) w) := by
  induction ks generalizing decode with
  | nil =>
    rw [survey, answers]
    apply congrArg decode
    funext s
    simp [retain, seen]
  | cons k ks ih =>
    rw [survey, answers, ih]
    apply congrArg decode
    funext s
    by_cases h : s = k
    · subst s
      simp [retain, seen]
    · simp [retain, seen, h]

/-- Width remaining after a list of queries. Pay once per query, count every
positional copy in the error. A second read of the same key cannot help. -/
def width (lo hi : Table α) (ks : List (List α)) (xs : List α) : Int :=
  positionalSum xs (omitted (seen ks) (fun s => hi s - lo s))

def complete (ks : List (List α)) (w endpoint : Table α) : Table α :=
  fun s => if s ∈ ks then w s else endpoint s

theorem width_eq (lo hi w : Table α) (ks : List (List α)) (xs : List α) :
    positionalSum xs (complete ks w hi) =
      positionalSum xs (complete ks w lo) + width lo hi ks xs := by
  unfold width
  rw [← sum_add]
  apply congrArg (positionalSum xs)
  funext s
  by_cases h : s ∈ ks
  · simp [complete, omitted, seen, h]
  · have hf : seen ks s = false := by simp [seen, h]
    simp only [complete, ite_eq_right h, omitted, hf, Bool.false_eq_true, ite_false]
    omega

/-- Every successful adaptive policy gives a feasible fixed plan. Take its
trace at the single lower-endpoint table, for every requested output at once. -/
theorem necessary {lo hi : Table α} {allowed : List (List α) → Prop}
    {requests : List α → Prop} {tol : Table α} {p : Policy α}
    (h : ∀ s, lo s ≤ hi s) (hp : Reliable lo hi allowed requests tol p) :
    allowed (traceKeys lo p) ∧
      ∀ xs, requests xs → width lo hi (traceKeys lo p) xs ≤ 2 * tol xs := by
  let ks := traceKeys lo p
  have hlow : Box lo hi lo := fun s => ⟨Int.le_refl _, h s⟩
  have hhigh : Box lo hi (complete ks lo hi) := by
    intro s
    have := h s
    unfold complete
    split <;> omega
  have he : answers lo p = answers (complete ks lo hi) p :=
    (indistinguishable lo (complete ks lo hi) p (by
      intro k hk
      unfold complete
      rw [ite_eq_left (show k ∈ ks from hk)])).1
  refine ⟨(hp lo hlow).1, ?_⟩
  intro xs hx
  have ha := ((hp lo hlow).2 xs hx).1
  have hb := ((hp _ hhigh).2 xs hx).2
  have hl : complete ks lo lo = lo := by
    funext s
    simp [complete]
  rw [← he, width_eq, hl] at hb
  change width lo hi ks xs ≤ 2 * tol xs
  omega

/-- Round down after adding the two reconstructed endpoints. -/
def midpoint (lo hi : Table α) (ks : List (List α)) (obs : Table α) : Table α :=
  fun xs => (positionalSum xs (complete ks obs lo) +
    positionalSum xs (complete ks obs hi)) / 2

theorem observed_complete (w endpoint : Table α) (ks : List (List α)) :
    complete ks (retain (seen ks) w) endpoint = complete ks w endpoint := by
  funext s
  by_cases h : s ∈ ks <;> simp [complete, retain, seen, h]

/-- Sufficiency is constructive, including the actual sequence of questions. -/
theorem sufficient {lo hi : Table α} {allowed : List (List α) → Prop}
    {requests : List α → Prop} {tol : Table α} {ks : List (List α)}
    (ha : allowed ks) (hb : ∀ xs, requests xs → width lo hi ks xs ≤ 2 * tol xs) :
    Reliable lo hi allowed requests tol (survey ks (midpoint lo hi ks)) := by
  intro w hw
  rw [survey_trace]
  refine ⟨ha, ?_⟩
  intro xs hx
  have hl : positionalSum xs (complete ks w lo) ≤ positionalSum xs w := by
    apply sum_mono
    intro s _
    unfold complete
    split
    · exact Int.le_refl _
    · exact (hw s).1
  have hu : positionalSum xs w ≤ positionalSum xs (complete ks w hi) := by
    apply sum_mono
    intro s _
    unfold complete
    split
    · exact Int.le_refl _
    · exact (hw s).2
  have he := width_eq lo hi w ks xs
  have ht := hb xs hx
  rw [survey_answers]
  simp only [midpoint, observed_complete]
  omega

/-- Exact simultaneous minimax feasibility. This equivalence compares
deterministic policies on the independent box with a combinatorial search
over fixed key sequences. No finiteness assumption on the output family. -/
theorem adaptive_iff_fixed {lo hi : Table α} (h : ∀ s, lo s ≤ hi s)
    (allowed : List (List α) → Prop) (requests : List α → Prop) (tol : Table α) :
    (∃ p, Reliable lo hi allowed requests tol p) ↔
      ∃ ks, allowed ks ∧ ∀ xs, requests xs → width lo hi ks xs ≤ 2 * tol xs := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨traceKeys lo p, necessary h hp⟩
  · rintro ⟨ks, ha, hb⟩
    exact ⟨survey ks (midpoint lo hi ks), sufficient ha hb⟩

/-- Exhaustive reference checker for a finite menu of allowed traces and
a finite output family. Each requested list can have a different tolerance. -/
def feasible (lo hi : Table α) (menu : List (List (List α)))
    (targets : List (List α)) (tol : Table α) : Bool :=
  menu.any fun ks => targets.all fun xs => decide (width lo hi ks xs ≤ 2 * tol xs)

theorem feasible_iff {lo hi : Table α} (h : ∀ s, lo s ≤ hi s)
    (menu : List (List (List α))) (targets : List (List α)) (tol : Table α) :
    feasible lo hi menu targets tol = true ↔
      ∃ p, Reliable lo hi (fun ks => ks ∈ menu) (fun xs => xs ∈ targets) tol p := by
  rw [adaptive_iff_fixed h]
  simp [feasible]

end TokenLib.Acquisition
