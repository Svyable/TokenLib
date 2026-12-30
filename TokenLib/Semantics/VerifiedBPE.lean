-- SPDX-License-Identifier: 0BSD
import Std

/-!
# Certified byte-pair encoding by concatenated-byte rank

The input is one already delimited byte segment. An ordinary vocabulary gives a
partial map from byte strings to ranks (also used as IDs), and a reverse lookup.
A whole-segment hit is used directly. Otherwise start from singleton bytes.
At every step compare *all* adjacent concatenations, choose the lowest rank
and break ties by leftmost current position. Repeat until no candidate remains.

The certificate is relative to the supplied rank table and segment boundaries.
A rank table must include all ordinary entries, including those that do not
appear in the output. No regex segmentation or special-token handling is assumed.
-/

namespace TokenLib.VerifiedBPE

abbrev Bytes := List UInt8
abbrev Pieces := List Bytes

structure Vocabulary where
  rank : Bytes → Option Nat
  bytes : Nat → Option Bytes

structure Move where
  index : Nat
  rank : Nat
  deriving DecidableEq, Repr

def Before (a b : Move) : Prop :=
  a.rank < b.rank ∨ (a.rank = b.rank ∧ a.index ≤ b.index)

instance (a b : Move) : Decidable (Before a b) := by unfold Before; infer_instance

theorem before_trans {a b c : Move} (h : Before a b) (g : Before b c) : Before a c := by
  unfold Before at *
  omega

theorem before_antisymm {a b : Move} (h : Before a b) (g : Before b a) : a = b := by
  unfold Before at *
  cases a; cases b
  simp only [Move.mk.injEq] at *
  omega

/-- A denotational description in terms of the given sequence, independent
of how candidates are enumerated. Indices refer to current pieces, not bytes. -/
def Candidate (v : Vocabulary) (ps : Pieces) (m : Move) : Prop :=
  ∃ a b tail, ps.drop m.index = a :: b :: tail ∧ v.rank (a ++ b) = some m.rank

def Winner (v : Vocabulary) (ps : Pieces) (m : Move) : Prop :=
  Candidate v ps m ∧ ∀ n, Candidate v ps n → Before m n

def Terminal (v : Vocabulary) (ps : Pieces) : Prop :=
  ∀ n, ¬ Candidate v ps n

def candidates (v : Vocabulary) (start : Nat) : Pieces → List Move
  | a :: b :: tail =>
    let later := candidates v (start + 1) (b :: tail)
    match v.rank (a ++ b) with
    | none => later
    | some r => ⟨start, r⟩ :: later
  | _ => []

theorem mem_candidates (v : Vocabulary) (ps : Pieces) (start : Nat) (m : Move) :
    m ∈ candidates v start ps ↔
      ∃ i a b tail, m.index = start + i ∧ ps.drop i = a :: b :: tail ∧
        v.rank (a ++ b) = some m.rank := by
  induction ps generalizing start with
  | nil => simp [candidates]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [candidates, List.not_mem_nil, false_iff]
      rintro ⟨_ | i, a, b, t, _, h, _⟩ <;> simp at h
    | cons y ys =>
      have aux : m ∈ candidates v start (x :: y :: ys) ↔
          (m.index = start ∧ v.rank (x ++ y) = some m.rank) ∨
          m ∈ candidates v (start + 1) (y :: ys) := by
        rw [candidates]
        cases m with
        | mk i r =>
          cases h : v.rank (x ++ y) <;> simp [eq_comm]
      rw [aux, ih]
      constructor
      · rintro (⟨hi, hr⟩ | ⟨i, a, b, t, hi, h, hr⟩)
        · exact ⟨0, x, y, ys, hi, rfl, hr⟩
        · exact ⟨i+1, a, b, t, by omega, h, hr⟩
      · rintro ⟨_ | i, a, b, t, hi, h, hr⟩
        · cases h
          exact Or.inl ⟨hi, hr⟩
        · exact Or.inr ⟨i, a, b, t, by omega, h, hr⟩

theorem enumerates (v : Vocabulary) (ps : Pieces) (m : Move) :
    m ∈ candidates v 0 ps ↔ Candidate v ps m := by
  rw [mem_candidates, Candidate]
  constructor
  · rintro ⟨i, a, b, t, hi, h, hr⟩
    exact ⟨a, b, t, by simpa [hi], hr⟩
  · rintro ⟨a, b, t, h, hr⟩
    exact ⟨m.index, a, b, t, (Nat.zero_add _).symm, h, hr⟩

def best : List Move → Option Move
  | [] => none
  | a :: as =>
    match best as with
    | none => some a
    | some b => if Before a b then some a else some b

theorem best_none (xs : List Move) : best xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [best]
  | cons x xs => rw [best]; split <;> simp <;> split <;> simp

theorem best_sound (xs : List Move) (m : Move) (h : best xs = some m) :
    m ∈ xs ∧ ∀ n ∈ xs, Before m n := by
  induction xs generalizing m with
  | nil => contradiction
  | cons x xs ih =>
    rw [best] at h
    cases hb : best xs with
    | none =>
      rw [(best_none xs).mp hb] at h ⊢
      cases h
      simp [Before]
    | some b =>
      obtain ⟨hm, hmin⟩ := ih b hb
      by_cases he : Before x b
      · simp only [hb, he, ↓reduceIte, Option.some.injEq] at h
        subst m
        refine ⟨List.mem_cons_self, ?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · simp [Before]
        · exact before_trans he (hmin _ hn)
      · simp only [hb, he, ↓reduceIte, Option.some.injEq] at h
        subst m
        refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · unfold Before at *; omega
        · exact hmin _ hn

def choose (v : Vocabulary) (ps : Pieces) := best (candidates v 0 ps)

theorem choose_none (v : Vocabulary) (ps : Pieces) :
    choose v ps = none ↔ Terminal v ps := by
  simp [choose, best_none, Terminal, ← enumerates, List.eq_nil_iff_forall_not_mem]

theorem choose_some (v : Vocabulary) (ps : Pieces) (m : Move) :
    choose v ps = some m ↔ Winner v ps m := by
  have sound (n : Move) (hn : choose v ps = some n) : Winner v ps n := by
    obtain ⟨hm, hb⟩ := best_sound _ _ hn
    exact ⟨(enumerates _ _ _).mp hm, fun k hk => hb k ((enumerates _ _ _).mpr hk)⟩
  refine ⟨sound m, fun h => ?_⟩
  cases hn : choose v ps with
  | none => exact False.elim ((choose_none _ _ |>.mp hn) m h.1)
  | some n =>
    have g := sound n hn
    exact congrArg some (before_antisymm (g.2 m h.1) (h.2 n g.1))

/-- Only the winning adjacent pair is replaced, leaving earlier and later
pieces intact. The fallback branch cannot be taken by a candidate. -/
def joinAt (ps : Pieces) (i : Nat) : Pieces :=
  match ps.drop i with
  | a :: b :: rest => ps.take i ++ ((a ++ b) :: rest)
  | _ => ps

theorem joinAt_exact {v : Vocabulary} {ps : Pieces} {m : Move} (h : Candidate v ps m) :
    (joinAt ps m.index).flatten = ps.flatten ∧
    (joinAt ps m.index).length + 1 = ps.length := by
  obtain ⟨a, b, tail, hd, _⟩ := h
  have hp := List.take_append_drop m.index ps
  rw [hd] at hp
  constructor
  · calc
      _ = (ps.take m.index ++ (a :: b :: tail)).flatten := by
        simp [joinAt, hd, List.flatten_cons, List.append_assoc]
      _ = _ := congrArg List.flatten hp
  · have hl := congrArg List.length hp
    simp only [List.length_append, List.length_cons] at hl
    simp only [joinAt, hd, List.length_append, List.length_cons]
    omega

def label (v : Vocabulary) (p : Bytes) : Option Nat := do
  let id ← v.rank p
  if v.bytes id = some p then some id else none

theorem label_iff (v : Vocabulary) (p : Bytes) (id : Nat) :
    label v p = some id ↔ v.rank p = some id ∧ v.bytes id = some p := by
  unfold label
  cases h : v.rank p with
  | none => simp
  | some r =>
    by_cases hr : v.bytes r = some p
    · simp [hr]
      intro he; rwa [← he]
    · simp [hr]
      intro he; rwa [← he]

def labels (v : Vocabulary) (ps : Pieces) := ps.mapM (label v)

def decode (v : Vocabulary) (ids : List Nat) : Option Bytes :=
  (ids.mapM v.bytes).map List.flatten

theorem labels_sound {v : Vocabulary} {ps : Pieces} {ids : List Nat}
    (h : labels v ps = some ids) :
    ids.mapM v.bytes = some ps ∧ ids.length = ps.length := by
  unfold labels at h
  induction ps generalizing ids with
  | nil =>
    simp at h
    subst ids
    exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    obtain ⟨id, hr, hp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨js, hj, he⟩ := Option.bind_eq_some_iff.mp hp
    cases he
    obtain ⟨hb, hl⟩ := ih hj
    simp [((label_iff _ _ _).mp hr).2, hb, hl]

/-- A complete byte alphabet and consistent inverse table give totality. -/
structure Complete (v : Vocabulary) : Prop where
  singleton : ∀ b, ∃ r, v.rank [b] = some r
  inverse : ∀ p r, v.rank p = some r → v.bytes r = some p

def Covered (v : Vocabulary) (ps : Pieces) : Prop :=
  ∀ p ∈ ps, ∃ r, v.rank p = some r

theorem labels_exist {v : Vocabulary} (hv : Complete v) {ps : Pieces} (h : Covered v ps) :
    ∃ ids, labels v ps = some ids := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    obtain ⟨r, hr⟩ := h p List.mem_cons_self
    obtain ⟨ids, hi⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hl := (label_iff v p r).mpr ⟨hr, hv.inverse _ _ hr⟩
    refine ⟨r :: ids, ?_⟩
    unfold labels at hi ⊢
    simp [hl, hi]

theorem joinAt_covered {v : Vocabulary} {ps : Pieces} {m : Move} (h : Candidate v ps m)
    (hc : Covered v ps) : Covered v (joinAt ps m.index) := by
  obtain ⟨a, b, tail, hd, hr⟩ := h
  intro q hq
  simp only [joinAt, hd, List.mem_append, List.mem_cons] at hq
  rcases hq with hs | rfl | ht
  · exact hc q (List.mem_of_mem_take hs)
  · exact ⟨m.rank, hr⟩
  · apply hc q
    apply List.mem_of_mem_drop (i := m.index)
    simp [hd, ht]

def seed (v : Vocabulary) (input : Bytes) : Pieces :=
  if input ≠ [] ∧ (v.rank input).isSome then [input] else input.map (fun b => [b])

theorem seed_flatten (v : Vocabulary) (input : Bytes) : (seed v input).flatten = input := by
  unfold seed
  split
  · simp
  · rename_i h; clear h; induction input <;> simp_all

theorem seed_covered {v : Vocabulary} (hv : Complete v) (input : Bytes) :
    Covered v (seed v input) := by
  unfold seed
  split
  · rename_i h
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact Option.isSome_iff_exists.mp h.2
  · intro p hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact hv.singleton b

/-- A declarative certificate. The finish constructor forbids early stopping.
Each intermediate piece must have a rank and a matching reverse entry. -/
inductive Run (v : Vocabulary) : Pieces → List Move → List Nat → Prop where
  | finish {ps ids} (stop : Terminal v ps) (valid : labels v ps = some ids) :
      Run v ps [] ids
  | merge {ps m ms ids} (valid : ∃ js, labels v ps = some js) (pick : Winner v ps m)
      (next : Run v (joinAt ps m.index) ms ids) : Run v ps (m :: ms) ids

def drive (v : Vocabulary) : Nat → Pieces → Option (List Move × List Nat)
  | 0, _ => none
  | fuel + 1, ps => do
    let js ← labels v ps
    match choose v ps with
    | none => return ([], js)
    | some m =>
      let (ms, ids) ← drive v fuel (joinAt ps m.index)
      return (m :: ms, ids)

def encode (v : Vocabulary) (input : Bytes) : Option (List Move × List Nat) :=
  let ps := seed v input
  drive v (ps.length + 1) ps

def verify (v : Vocabulary) (input : Bytes) (moves : List Move) (ids : List Nat) : Bool :=
  decide (encode v input = some (moves, ids))

theorem drive_sound {v : Vocabulary} {fuel : Nat} {ps : Pieces} {ms : List Move} {ids : List Nat}
    (h : drive v fuel ps = some (ms, ids)) : Run v ps ms ids := by
  induction fuel generalizing ps ms ids with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at h
    obtain ⟨js, hj, hid⟩ := Option.bind_eq_some_iff.mp h
    cases hc : choose v ps with
    | none =>
      rw [hc] at hid
      cases hid
      exact .finish ((choose_none _ _).mp hc) hj
    | some m =>
      rw [hc] at hid
      obtain ⟨⟨tail, output⟩, ht, he⟩ := Option.bind_eq_some_iff.mp hid
      cases he
      exact .merge ⟨_, hj⟩ ((choose_some _ _ _).mp hc) (ih ht)

theorem Run.complete {v : Vocabulary} {ps : Pieces} {ms : List Move} {ids : List Nat}
    (h : Run v ps ms ids) {fuel : Nat} (hl : ps.length < fuel) :
    drive v fuel ps = some (ms, ids) := by
  induction h generalizing fuel with
  | @finish ps ids hstop hvalid =>
    cases fuel with
    | zero => omega
    | succ n => simp [drive, hvalid, (choose_none _ _).mpr hstop]
  | @merge ps m ms ids hvalid hpick _ ih =>
    obtain ⟨js, hj⟩ := hvalid
    cases fuel with
    | zero => omega
    | succ n =>
      have hlength := (joinAt_exact hpick.1).2
      have ht := ih (fuel := n) (by omega)
      simp [drive, hj, (choose_some _ _ _).mpr hpick, ht]

theorem encode_iff (v : Vocabulary) (input : Bytes) (ms : List Move) (ids : List Nat) :
    encode v input = some (ms, ids) ↔ Run v (seed v input) ms ids :=
  ⟨drive_sound, fun h => h.complete (Nat.lt_succ_self _)⟩

/-- Acceptance iff every claimed move is eligible and precedes every competing
pair at its turn, every emitted ID is valid, and the final state is irreducible. -/
theorem verify_iff (v : Vocabulary) (input : Bytes) (ms : List Move) (ids : List Nat) :
    verify v input ms ids = true ↔ Run v (seed v input) ms ids := by
  rw [verify, decide_eq_true_eq, encode_iff]

theorem unique_run {v : Vocabulary} {ps : Pieces} {ms ns : List Move} {ids js : List Nat}
    (ha : Run v ps ms ids) (hb : Run v ps ns js) : ms = ns ∧ ids = js := by
  have h := (ha.complete (Nat.lt_succ_self _)).symm.trans (hb.complete (Nat.lt_succ_self _))
  exact Prod.mk.inj (Option.some.inj h)

theorem Run.result {v : Vocabulary} {ps : Pieces} {ms : List Move} {ids : List Nat}
    (h : Run v ps ms ids) :
    decode v ids = some ps.flatten ∧ ms.length + ids.length = ps.length ∧
    ∃ pieces, ids.mapM v.bytes = some pieces ∧ Terminal v pieces := by
  induction h with
  | finish stop valid =>
    obtain ⟨hbytes, hlen⟩ := labels_sound valid
    exact ⟨by rw [decode, hbytes]; rfl, by simp [hlen], _, hbytes, stop⟩
  | merge _ pick _ ih =>
    obtain ⟨hf, hl⟩ := joinAt_exact pick.1
    exact ⟨ih.1.trans (congrArg some hf), by rw [List.length_cons]; omega, ih.2.2⟩

/-- Round-trip and terminal optimality against all currently available pairs.
No minimum-count assertion is made about this greedy rule. -/
theorem verified_result {v : Vocabulary} {input : Bytes} {ms : List Move} {ids : List Nat}
    (h : verify v input ms ids = true) :
    decode v ids = some input ∧ ms.length + ids.length = (seed v input).length ∧
    ∃ pieces, ids.mapM v.bytes = some pieces ∧ Terminal v pieces := by
  simpa only [seed_flatten] using ((verify_iff _ _ _ _).mp h).result

theorem drive_total {v : Vocabulary} (hv : Complete v) (fuel : Nat) (ps : Pieces)
    (hl : ps.length < fuel) (hc : Covered v ps) :
    ∃ ms ids, drive v fuel ps = some (ms, ids) := by
  induction fuel generalizing ps with
  | zero => omega
  | succ n ih =>
    obtain ⟨js, hj⟩ := labels_exist hv hc
    cases he : choose v ps with
    | none => exact ⟨[], js, by simp [drive, hj, he]⟩
    | some m =>
      have hm := ((choose_some _ _ _).mp he).1
      have hlen := (joinAt_exact hm).2
      obtain ⟨ms, ids, ht⟩ := ih _ (by omega) (joinAt_covered hm hc)
      exact ⟨m :: ms, ids, by simp [drive, he, hj, ht]⟩

theorem total {v : Vocabulary} (hv : Complete v) (input : Bytes) :
    ∃ ms ids, verify v input ms ids = true ∧ decode v ids = some input := by
  obtain ⟨ms, ids, hr⟩ := drive_total hv _ _ (Nat.lt_succ_self _) (seed_covered hv input)
  have h : verify v input ms ids = true := (decide_eq_true hr)
  exact ⟨ms, ids, h, (verified_result h).1⟩


/-! ## Complete ordinary table check

For compact vocabularies with contiguous IDs, check the entire reverse array
and the entire forward dictionary. This excludes an omitted candidate even
when all claimed output IDs decode correctly. A separate provenance check
is required to identify the supplied table with a particular release.
-/

def fromTable (rows : Array Bytes) (ranks : Std.HashMap Bytes Nat) : Vocabulary :=
  ⟨fun p => ranks[p]?, fun r => rows[r]?⟩

structure Exact (v : Vocabulary) : Prop extends Complete v where
  reverse : ∀ r p, v.bytes r = some p → p ≠ [] ∧ v.rank p = some r

def tableOK (rows : Array Bytes) (ranks : Std.HashMap Bytes Nat) : Bool :=
  (List.range 256).all (fun n => ranks[[UInt8.ofNat n]]?.isSome) &&
  ranks.toList.all (fun x => rows[x.2]? == some x.1) &&
  (List.range rows.size).all (fun r =>
    if h : r < rows.size then !rows[r].isEmpty && ranks[rows[r]]? == some r else false)

theorem tableOK_iff (rows : Array Bytes) (ranks : Std.HashMap Bytes Nat) :
    tableOK rows ranks = true ↔ Exact (fromTable rows ranks) := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨hbase, hf⟩, hb⟩
    constructor
    · constructor
      · intro b
        have h := hbase b.toNat b.toNat_lt
        simpa only [fromTable, UInt8.ofNat_toNat, Option.isSome_iff_exists] using h
      · intro p r h
        exact hf (p, r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    · intro r p h
      obtain ⟨hr, ep⟩ := Array.getElem?_eq_some_iff.mp h
      subst p
      simpa only [fromTable, dite_eq_left hr, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq] using hb r hr
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n _
      exact Option.isSome_iff_exists.mpr (h.singleton _)
    · rintro ⟨p, r⟩ hr
      exact h.inverse _ _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hr)
    · intro r hr
      simpa only [fromTable, dite_eq_left hr, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq] using h.reverse r _ (Array.getElem?_eq_getElem hr)

theorem table_exact_rank {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) (p : Bytes) (r : Nat) :
    ranks[p]? = some r ↔ rows[r]? = some p := by
  have hv := (tableOK_iff _ _).mp h
  exact ⟨hv.inverse _ _, fun he => (hv.reverse _ _ he).2⟩

theorem table_coverage {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) (p : Bytes) :
    (∃ r, ranks[p]? = some r) ↔ p ∈ rows := by
  simp only [table_exact_rank h, Array.mem_iff_getElem?]

theorem table_total {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) (input : Bytes) :
    ∃ ms ids, verify (fromTable rows ranks) input ms ids = true ∧
      decode (fromTable rows ranks) ids = some input :=
  total ((tableOK_iff _ _).mp h).toComplete input


/-- The winner must precede *every* eligible index in the original array,
including an overlapping pair absent from the reported merge trace. -/
theorem no_skipped_pair {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) {ps : Pieces} {m : Move} {ms : List Move} {ids : List Nat}
    (run : Run (fromTable rows ranks) ps (m :: ms) ids)
    {i r : Nat} {a b : Bytes} {tail : Pieces}
    (pair : ps.drop i = a :: b :: tail) (entry : rows[r]? = some (a ++ b)) :
    m.rank < r ∨ (m.rank = r ∧ m.index ≤ i) := by
  cases run with
  | merge _ pick _ =>
    exact pick.2 ⟨i, r⟩ ⟨a, b, tail, pair, (table_exact_rank h _ _).mpr entry⟩

/-- A duplicate ordinary byte string would have to return two different
ranks from a single lookup. -/
theorem table_no_alias {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) {p : Bytes} {i j : Nat}
    (hi : rows[i]? = some p) (hj : rows[j]? = some p) : i = j := by
  rw [← table_exact_rank h] at hi hj
  exact Option.some.inj (hi.symm.trans hj)

/-! ## Supplied segment boundaries

A multi-segment trace also binds each segment to the original bytes. Checking
does not permit empty insertions. Determinism here is conditional on *fixed*
boundaries: two different partitions can produce different token counts.
-/

structure SegmentTrace where
  input : Bytes
  moves : List Move
  ids : List Nat
  deriving DecidableEq, Repr

def verifySegments (v : Vocabulary) (source : Bytes) (ss : List SegmentTrace) : Bool :=
  decide (ss.flatMap SegmentTrace.input = source) &&
    ss.all (fun s => !s.input.isEmpty && verify v s.input s.moves s.ids)

theorem verifySegments_iff (v : Vocabulary) (source : Bytes) (ss : List SegmentTrace) :
    verifySegments v source ss = true ↔
      ss.flatMap SegmentTrace.input = source ∧
      ∀ s ∈ ss, s.input ≠ [] ∧ Run v (seed v s.input) s.moves s.ids := by
  simp [verifySegments, List.all_eq_true, verify_iff]

theorem decode_append {v : Vocabulary} {a b : Bytes} {xs ys : List Nat}
    (ha : decode v xs = some a) (hb : decode v ys = some b) :
    decode v (xs ++ ys) = some (a ++ b) := by
  unfold decode at *
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp [hp, hq]

theorem verified_segments {v : Vocabulary} {source : Bytes} {ss : List SegmentTrace}
    (h : verifySegments v source ss = true) :
    decode v (ss.flatMap SegmentTrace.ids) = some source := by
  obtain ⟨rfl, hs⟩ := (verifySegments_iff _ _ _).mp h
  clear h
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have first := verified_result ((verify_iff _ _ _ _).mpr (hs s List.mem_cons_self).2)
    rw [List.flatMap_cons, List.flatMap_cons]
    exact decode_append first.1 (ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)))

theorem fixed_partition_unique {v : Vocabulary} {source : Bytes} {ss ts : List SegmentTrace}
    (hs : verifySegments v source ss = true) (ht : verifySegments v source ts = true)
    (he : ss.map SegmentTrace.input = ts.map SegmentTrace.input) : ss = ts := by
  have ps := ((verifySegments_iff _ _ _).mp hs).2
  have pt := ((verifySegments_iff _ _ _).mp ht).2
  clear hs ht
  induction ss generalizing ts with
  | nil => simpa using he
  | cons s ss ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨hsn, htls⟩ := List.forall_mem_cons.mp ps
      obtain ⟨htn, htlt⟩ := List.forall_mem_cons.mp pt
      obtain ⟨hin, htail⟩ := List.cons.inj he
      have hrun := hsn.2
      change s.input = t.input at hin
      rw [hin] at hrun
      obtain ⟨hm, hi⟩ := unique_run hrun htn.2
      have hst : s = t := by
        cases s; cases t
        cases hin; cases hm; cases hi; rfl
      rw [hst, ih htail htls htlt]

/-- End-to-end certificate relative to the full supplied table and segment
partition. Both the winning moves and absence of a final eligible pair are
checked separately on each segment. -/
theorem verified_segments_sound {v : Vocabulary} {source : Bytes} {ss : List SegmentTrace}
    (h : verifySegments v source ss = true) :
    decode v (ss.flatMap SegmentTrace.ids) = some source ∧
    ss.flatMap SegmentTrace.input = source ∧
    ∀ s ∈ ss, s.input ≠ [] ∧ Run v (seed v s.input) s.moves s.ids ∧
      ∃ ps, s.ids.mapM v.bytes = some ps ∧ Terminal v ps := by
  obtain ⟨he, hs⟩ := (verifySegments_iff _ _ _).mp h
  refine ⟨verified_segments h, he, ?_⟩
  intro s hmem
  obtain ⟨hne, hr⟩ := hs _ hmem
  exact ⟨hne, hr, hr.result.2.2⟩

/-- Every actual partition into nonempty segments has a valid trace, for
every string, irrespective of its script, language or normalization. -/
theorem every_partition {rows : Array Bytes} {ranks : Std.HashMap Bytes Nat}
    (h : tableOK rows ranks = true) (parts : List Bytes) (nonempty : ∀ p ∈ parts, p ≠ []) :
    ∃ ss, ss.map SegmentTrace.input = parts ∧
      verifySegments (fromTable rows ranks) parts.flatten ss = true := by
  induction parts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p parts ih =>
    obtain ⟨ss, he, hv⟩ := ih (fun q hq => nonempty _ (List.mem_cons_of_mem _ hq))
    obtain ⟨moves, ids, hp, _⟩ := table_total h p
    refine ⟨⟨p,moves,ids⟩ :: ss, by simp [he], ?_⟩
    rw [verifySegments_iff] at hv ⊢
    exact ⟨by rw [List.flatMap_def, List.map_cons, he],
      List.forall_mem_cons.mpr ⟨⟨nonempty p List.mem_cons_self, (verify_iff _ _ _ _).mp hp⟩, hv.2⟩⟩

/-- The final ID stream alone identifies the original Unicode string, even
if the two senders have different segmenters. No assumption of normalization. -/
theorem ids_identify_source {v : Vocabulary} {a b : String} {ss ts : List SegmentTrace}
    (ha : verifySegments v a.toUTF8.data.toList ss = true)
    (hb : verifySegments v b.toUTF8.data.toList ts = true)
    (he : ss.flatMap SegmentTrace.ids = ts.flatMap SegmentTrace.ids) : a = b := by
  have h := verified_segments ha
  rw [he, verified_segments hb] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (Option.some.inj h.symm)))

end TokenLib.VerifiedBPE
