-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.Acquisition
import TokenLib.Semantics.Multiplicity

/-!
# Sharp worst-case cost of replacing adaptive binary queries

Any deterministic depth-d coefficient policy with binary replies can be
simulated by a fixed list of at most 2^d - 1 keys. A family of correlated
binary singleton coefficients attains this bound for just one positional
total. A staircase with unknown height m has sum m. Binary search recovers
it, while adjacent heights differ at exactly one mandatory key.
-/

namespace TokenLib.BinaryQueries

open Acquisition Sparse

variable {α : Type}

def Binary (w : Table α) : Prop := ∀ k, w k = 0 ∨ w k = 1

/-- Collect both branches even if some of them are unreachable. -/
def flatten : Nat → Policy α → List (List α)
  | 0, _ => []
  | _ + 1, .done _ => []
  | d + 1, .ask k next => k :: (flatten d (next 0) ++ flatten d (next 1))

theorem flatten_size (d : Nat) (p : Policy α) :
    (flatten d p).length < 2^d := by
  induction d generalizing p with
  | zero => simp [flatten]
  | succ d ih =>
    cases p with
    | done z =>
      have h := ih (.done z)
      rw [Nat.pow_succ]
      simp only [flatten, List.length_nil]
      omega
    | ask k next =>
      have hl := ih (next 0)
      have hr := ih (next 1)
      simp only [flatten, List.length_cons, List.length_append, Nat.pow_succ]
      omega

/-- The depth assumption is only on the actual transcript of this table. -/
theorem covered {w : Table α} (hw : Binary w) (d : Nat) (p : Policy α)
    (h : (traceKeys w p).length ≤ d) :
    ∀ s ∈ traceKeys w p, s ∈ flatten d p := by
  induction d generalizing p with
  | zero =>
    cases p with
    | done => simp [traceKeys]
    | ask => simp [traceKeys] at h
  | succ d ih =>
    cases p with
    | done => simp [traceKeys]
    | ask k next =>
      simp only [traceKeys, List.length_cons, Nat.succ_le_succ_iff] at h
      intro s hs
      rw [traceKeys] at hs
      rw [flatten]
      rcases List.mem_cons.mp hs with he | ht
      · exact List.mem_cons.mpr (.inl he)
      · have hm := ih (next (w k)) h s ht
        apply List.mem_cons_of_mem
        rcases hw k with hk | hk
        · rw [hk] at hm
          exact List.mem_append_left _ hm
        · rw [hk] at hm
          exact List.mem_append_right _ hm

/-- One nonadaptive survey agrees on every output, not just a single total.
The bound concerns unit query counts and permits repeated reads. -/
theorem fixed_simulation [DecidableEq α] (d : Nat) (p : Policy α) :
    ∃ ks : List (List α), ks.length < 2^d ∧
      ∀ w, Binary w → (traceKeys w p).length ≤ d →
        answers w (survey ks (fun obs => answers obs p)) = answers w p := by
  refine ⟨flatten d p, flatten_size d p, ?_⟩
  intro w hw h
  rw [survey_answers]
  symm
  refine (indistinguishable w _ p ?_).1
  intro s hs
  simp [retain, seen, covered hw d p h s hs]

/-- List of the n singleton indices in descending order. -/
def indices : Nat → List Nat
  | 0 => []
  | n + 1 => n :: indices n

theorem occurrence (n i : Nat) :
    Multiplicity.count (indices n) [i] = if i < n then 1 else 0 := by
  induction n with
  | zero => simp [indices, Multiplicity.count]
  | succ n ih =>
    rw [indices, Multiplicity.count, ih, Multiplicity.count_empty]
    split <;> split <;> split <;> omega

/-- Exactly the first m singleton coefficients have value one. -/
def stair (m : Nat) : Table Nat
  | [i] => if i < m then 1 else 0
  | _ => 0

theorem binary_stair (m : Nat) : Binary (stair m) := by
  intro s
  cases s with
  | nil => exact Or.inl rfl
  | cons i rest =>
    cases rest with
    | nil => rw [stair]; split <;> simp
    | cons => exact Or.inl rfl

theorem adjacent (m : Nat) :
    stair (m + 1) = fun s => stair m s + if s = [m] then 1 else 0 := by
  funext s
  cases s with
  | nil => rfl
  | cons i rest =>
    cases rest with
    | nil =>
      simp only [stair, List.cons.injEq, and_true]
      split <;> split <;> split <;> omega
    | cons j js => simp [stair]

/-- On the single target of length n the total is the hidden height. -/
theorem total_stair (n m : Nat) (h : m ≤ n) :
    positionalSum (indices n) (stair m) = (m : Int) := by
  induction m with
  | zero =>
    have hz : stair 0 = fun _ => 0 := by
      funext s
      cases s with
      | nil => rfl
      | cons i rest => cases rest <;> simp [stair]
    rw [hz]
    exact Multiplicity.sum_zero _
  | succ m ih =>
    rw [adjacent, sum_add, ih (by omega), Multiplicity.sum_single, occurrence,
      ite_eq_left (show m < n by omega)]
    omega

/-- Search the half-open interval [a, a+2^d). -/
def search : Nat → Nat → Policy Nat
  | 0, a => .done (fun _ => a)
  | d + 1, a => .ask [a + 2^d - 1] fun bit =>
      if bit = 0 then search d a else search d (a + 2^d)

theorem search_exact (d a m : Nat) (hl : a ≤ m) (hu : m < a + 2^d) :
    (traceKeys (stair m) (search d a)).length = d ∧
      ∀ xs, answers (stair m) (search d a) xs = (m : Int) := by
  induction d generalizing a with
  | zero =>
    have he : a = m := by simp only [Nat.pow_zero] at hu; omega
    subst a
    exact ⟨rfl, fun _ => rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hu
    have hp : 0 < (2 : Nat)^d := Nat.pow_pos (by decide)
    rw [search, traceKeys, List.length_cons, answers]
    by_cases h : m < a + 2^d
    · have hs : stair m [a + 2^d - 1] = 0 := by
        rw [stair, ite_eq_right (by omega)]
      simp [hs]
      exact ⟨congrArg Nat.succ (ih a hl h).1, (ih a hl h).2⟩
    · have hs : stair m [a + 2^d - 1] = 1 := by
        rw [stair, ite_eq_left (by omega)]
      have step := ih (a + 2^d) (by omega) (by omega)
      simp [hs]
      exact ⟨congrArg Nat.succ step.1, step.2⟩

/-- Any fixed list yielding the target from all admissible heights must
contain each singleton. The decoder is completely unrestricted. -/
theorem mandatory (n : Nat) (ks : List (List Nat)) (decode : List Int → Int)
    (h : ∀ m, m ≤ n → decode (ks.map (stair m)) = positionalSum (indices n) (stair m))
    (i : Nat) (hi : i < n) : [i] ∈ ks := by
  by_cases hm : [i] ∈ ks
  · exact hm
  · have he : ks.map (stair (i + 1)) = ks.map (stair i) := by
      apply List.map_congr_left
      intro k hk
      have hn : k ≠ [i] := fun e => hm (e ▸ hk)
      rw [adjacent]
      simp [hn]
    have ha := h (i + 1) hi
    have hb := h i (by omega)
    rw [total_stair _ _ hi, he] at ha
    rw [total_stair _ _ (by omega)] at hb
    omega

theorem enough_keys (n : Nat) (ks : List (List Nat))
    (h : ∀ i, i < n → [i] ∈ ks) : n ≤ ks.length := by
  induction n generalizing ks with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hm : [n] ∈ ks := h n (by omega)
    have hs : n ≤ (ks.erase [n]).length := by
      apply ih
      intro i hi
      have hn : [i] ≠ [n] := by
        intro he
        have := (List.cons.inj he).1
        omega
      exact (List.mem_erase_of_ne hn).mpr (h i (by omega))
    rw [List.length_erase_of_mem hm] at hs
    have hp : 0 < ks.length := List.length_pos_of_mem hm
    omega

theorem fixed_lower (n : Nat) (ks : List (List Nat)) (decode : List Int → Int)
    (h : ∀ m, m ≤ n → decode (ks.map (stair m)) = positionalSum (indices n) (stair m)) :
    n ≤ ks.length :=
  enough_keys n ks (mandatory n ks decode h)

/-- A fixed scan of precisely n coefficients suffices. -/
def scan (n : Nat) : List (List Nat) := (indices n).map fun i => [i]

theorem scan_size (n : Nat) : (scan n).length = n := by
  unfold scan
  rw [List.length_map]
  induction n with
  | zero => rfl
  | succ n ih => rw [indices, List.length_cons, ih]

theorem scan_sum (n m : Nat) :
    ((scan n).map (stair m)).sum = (if m ≤ n then (m : Int) else (n : Int)) := by
  induction n with
  | zero =>
    change (0 : Int) = _
    split <;> omega
  | succ n ih =>
    change (([n] :: scan n).map (stair m)).sum = _
    rw [List.map_cons, List.sum_cons, stair, ih]
    split <;> split <;> split <;> omega

theorem scan_exact (n m : Nat) (h : m ≤ n) :
    ((scan n).map (stair m)).sum = positionalSum (indices n) (stair m) := by
  rw [scan_sum, ite_eq_left h, total_stair n m h]

/-- The fixed simulation bound is attained at every depth, with one
requested total. The search asks d questions. Any exact nonadaptive
decoder must see at least 2^d - 1 replies, and the scan attains this. -/
theorem sharp (d : Nat) :
    let n : Nat := 2^d - 1
    (∀ m, m ≤ n →
      (traceKeys (stair m) (search d 0)).length = d ∧
      answers (stair m) (search d 0) (indices n) = positionalSum (indices n) (stair m)) ∧
    (∀ ks : List (List Nat), ∀ decode : List Int → Int,
      (∀ m, m ≤ n → decode (ks.map (stair m)) = positionalSum (indices n) (stair m)) →
      n ≤ ks.length) ∧
    (scan n).length = n ∧
    ∀ m, m ≤ n → ((scan n).map (stair m)).sum = positionalSum (indices n) (stair m) := by
  intro n
  refine ⟨?_, fixed_lower n, scan_size n, scan_exact n⟩
  intro m hm
  have hp : 0 < (2 : Nat)^d := Nat.pow_pos (by decide)
  have hs := search_exact d 0 m (Nat.zero_le m) (by unfold n at hm; omega)
  exact ⟨hs.1, (hs.2 _).trans (total_stair n m hm).symm⟩

/-- Every adaptive solver of the staircase needs enough depth for all
adjacent cuts to occur in its binary tree. -/
theorem depth_lower (n d : Nat) (p : Policy Nat)
    (cost : ∀ m, m ≤ n → (traceKeys (stair m) p).length ≤ d)
    (exactOn : ∀ m, m ≤ n →
      answers (stair m) p (indices n) = positionalSum (indices n) (stair m)) :
    n < 2^d := by
  apply Nat.lt_of_le_of_lt _ (flatten_size d p)
  apply enough_keys
  intro i hi
  by_cases hm : [i] ∈ flatten d p
  · exact hm
  · have same := (indistinguishable (stair i) (stair (i+1)) p (by
      intro k hk
      have hn : k ≠ [i] := by
        intro he
        subst k
        exact hm (covered (binary_stair i) d p (cost i (by omega)) _ hk)
      rw [adjacent]
      simp [hn])).1
    have he := congrFun same (indices n)
    rw [exactOn i (by omega), exactOn (i+1) hi,
      total_stair n i (by omega), total_stair n (i+1) hi] at he
    omega

end TokenLib.BinaryQueries
