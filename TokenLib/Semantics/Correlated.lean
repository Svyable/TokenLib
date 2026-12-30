/-
SPDX-License-Identifier: 0BSD
-/
import TokenLib.Semantics.InteractionAudit

/-!
# Correlation can make adaptive queries strictly cheaper

Four tables encode a route and a payload. The route selects which of two
coefficients contains the payload. The two payload coefficients can never
both be positive. All queries, including arbitrary off-domain lists, return
individual coefficients. The target is the full positional sum on [0, 1].
-/

namespace TokenLib.Correlated

abbrev World := Bool × Bool

inductive Sensor where
  | route | left | right | silent
  deriving DecidableEq

def classify : List Nat → Sensor
  | [0] => .route
  | [1] => .left
  | [0, 1] => .right
  | _ => .silent

def reading (w : World) : Sensor → Int
  | .route => if w.1 then 1 else 0
  | .left => if w.1 then 0 else if w.2 then 2 else 0
  | .right => if w.1 && w.2 then 2 else 0
  | .silent => 0

def table (w : World) (key : List Nat) : Int :=
  reading w (classify key)

def total (w : World) : Int := positionalSum [0, 1] (table w)

/-- Every queried entry really is the extracted coefficient of a valuation. -/
theorem realized (w : World) (key : List Nat) :
    finiteWeight key (valuationFromInteractions (table w)) = table w key :=
  finiteWeight_fromInteractions key (table w)

def first : List Nat := [0]

def next (r : Int) : List Nat := if r = 0 then [1] else [0, 1]

def response (r payload : Int) : Int := r + payload

/-- One routing query and one selected query recover the exact sum. -/
theorem adaptive_exact (w : World) :
    response (table w first) (table w (next (table w first))) = total w := by
  rcases w with ⟨r, a⟩
  cases r <;> cases a <;> decide

/-- Without the route, zero payload hides the route. Without a payload
sensor, taking its route hides the payload. -/
def witnesses (a b : Sensor) : World × World :=
  if a ≠ .route ∧ b ≠ .route then ((false, false), (true, false))
  else if a ≠ .left ∧ b ≠ .left then ((false, false), (false, true))
  else ((true, false), (true, true))

private theorem indistinguishable (a b : Sensor) :
    let p := witnesses a b
    reading p.1 a = reading p.2 a ∧ reading p.1 b = reading p.2 b ∧
      total p.1 ≠ total p.2 := by
  cases a <;> cases b <;> decide

theorem pair_fails (k l : List Nat) :
    ∃ x y : World, table x k = table y k ∧ table x l = table y l ∧
      total x ≠ total y := by
  let p := witnesses (classify k) (classify l)
  exact ⟨p.1, p.2, indistinguishable (classify k) (classify l)⟩

/-- Even repeated keys and keys outside the four positional subsets are allowed. -/
theorem fixed_collision (keys : List (List Nat)) (h : keys.length ≤ 2) :
    ∃ x y : World, keys.map (table x) = keys.map (table y) ∧ total x ≠ total y := by
  cases keys with
  | nil => exact ⟨(false, false), (true, false), rfl, by decide⟩
  | cons k ks =>
    cases ks with
    | nil =>
      obtain ⟨x, y, hk, _, ht⟩ := pair_fails k k
      exact ⟨x, y, by simp only [List.map_cons, List.map_nil, hk], ht⟩
    | cons l ls =>
      cases ls with
      | nil =>
        obtain ⟨x, y, hk, hl, ht⟩ := pair_fails k l
        exact ⟨x, y, by simp only [List.map_cons, List.map_nil, hk, hl], ht⟩
      | cons m ms =>
        simp only [List.length_cons] at h
        omega

/-- Any fixed query list with any exact decoder needs at least three entries. -/
theorem fixed_lower_bound (keys : List (List Nat)) (decode : List Int → Int)
    (h : ∀ w, decode (keys.map (table w)) = total w) : 3 ≤ keys.length := by
  by_cases hs : keys.length ≤ 2
  · obtain ⟨x, y, he, ht⟩ := fixed_collision keys hs
    exact False.elim (ht ((h x).symm.trans ((congrArg decode he).trans (h y))))
  · omega

/-- The fixed lower bound is attained. The baseline is known to vanish. -/
theorem fixed_three_exact (w : World) :
    ([[0], [1], [0, 1]].map (table w)).sum = total w := by
  rcases w with ⟨r, a⟩
  cases r <;> cases a <;> decide

end TokenLib.Correlated
