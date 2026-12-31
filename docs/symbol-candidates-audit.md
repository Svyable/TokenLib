# Symbol candidates — 50-calibration audit of PRs #16 and #17

**Label: written audit.** This document is a read-only review of two proposal
ledgers against landed repository usage. Nothing in it is kernel-verified, no
Lean was compiled for it, and it certifies no proof. Where an anchor's proof
status is mentioned, it is the status *reported by the ledgers' own receipts*
plus live PR state checked on 2026-12-31 — not a replay by this audit.

- Audited texts: PR #16 (`docs/symbol-candidates-v1/`, head branch
  `docs/svyable-symbols-candidate-cohort-v1`) and PR #17
  (`docs/symbol-candidates-v1-batch2/`, branch
  `docs/svyable-symbols-candidate-cohort-2`), read in full (bodies, ledgers,
  galleries, checkers).
- Baseline: TokenLib `main` at `cd85545eb610efd85f80ab672f1a6f1d09f22974`.
- Scope rule: verdicts are **TokenLib-internal**. A meaning is CONFIRMED only
  if landed TokenLib code/docs use it as stated and at least one real consumer
  in this repo depends on it. External anchors (MathEconLib, AgriLib) are
  recorded per row as evidence about the *mathematics*, and do not by
  themselves confirm the *TokenLib symbol*.
- Verdict precedence when several classes apply: CONFLICTED > AMBIGUOUS >
  UNSUPPORTED > CONFIRMED. Every applicable finding is listed in the row's
  evidence even when a higher-precedence verdict is shown.
- Method: full-text grep of `main` for every candidate ID, ASCII alias, TeX
  alias, display name and concept phrase; read of the canonical catalog
  (`docs/tokens.json`, 103 entries) and `catalog/CALIBRATION.md`; both
  cohorts' `check.py` suites executed by this audit (both pass — see §4);
  live PR state of all ten external anchors; read-only spot-reads of three
  pinned sources (no builds).

## 1. Verdict table

| # | Candidate (ledger ID suffix) | Verdict | External anchor (live state, 2026-12-31) |
|---|---|---|---|
| 1 | Measurement deficit (`measure-deficit`) | **AMBIGUOUS** | MathEconLib #2035, OPEN |
| 2 | Oriented TV slack (`oriented-tv-slack`) | **UNSUPPORTED** | MathEconLib #2036, OPEN |
| 3 | Rank-local certificate arity (`garbling-local-arity`) | **AMBIGUOUS** | MathEconLib #2028, OPEN draft |
| 4 | Observed threshold trace count (`threshold-trace-count`) | **UNSUPPORTED** | MathEconLib #2038, OPEN draft |
| 5 | Least liquidity line (`least-liquidity`) | **UNSUPPORTED** | AgriLib #27, **MERGED** 2026-12-29 |
| 6 | Normalized shortfall utility gap (`shortfall-utility-gap`) | **UNSUPPORTED** | MathEconLib #2029, OPEN |
| 7 | Rectangular noise radius (`rectangular-noise-radius`) | **UNSUPPORTED** | MathEconLib #2030, OPEN draft |
| 8 | Stationary reward variance ceiling (`stationary-reward-ceiling`) | **UNSUPPORTED** | MathEconLib #2032, OPEN draft |
| 9 | Supported unit price set (`supported-unit-price-set`) | **AMBIGUOUS** | MathEconLib #2037, OPEN draft |
| 10 | Quadratic moment loss ambiguity cap (`quadratic-moment-ambiguity`) | **AMBIGUOUS** | MathEconLib #2039, OPEN |

Totals: **0 CONFIRMED, 4 AMBIGUOUS, 6 UNSUPPORTED, 0 CONFLICTED, 0 RETIRE.**

The single most important number in this audit is the first one: **no
candidate is load-bearing anywhere in TokenLib yet.** Every ID, alias and
name returns zero hits on `main` (method above), neither open PR #19
(Symbol Workshop) nor #20 references any candidate, and both ledgers record
`unicode_codepoint: null`, `tokenizer_id: null` for all ten. The candidates
are precisely what their charter says — unallocated proposals — and the
verdicts below measure exactly that gap, row by row.

## 2. Evidence per row

### #1 Measurement deficit — AMBIGUOUS
Meaning as stated (#16 ledger): `dim(range(P ∘ inclusion(ker M)))` for linear
`M:B→Y`, `P:B→V`, `B` a finite-dimensional real vector space.
- Two readings inside one record. The inputs and formula are purely linear,
  but the hypotheses and the entire falsifier concern a *finite-law* version
  ("The finite-law version requires strictly positive mass for necessity";
  falsifier: a mass-one law on cell 0), and the cited declarations mix the
  two settings (`exists_linear_probes_iff`,
  `exists_identifying_probes_iff`, `isPointIdentified_finDist_iff`, all in
  `LinearCompletion.lean` at `46825d5`). The formula does not literally apply
  to a `FinDist` law (no `ker`/`range`); the finite-law analog is a rank
  count the record never writes down. A consumer cannot tell from the record
  whether the symbol denotes the linear dimension only, or that dimension
  plus an unstated finite-law counterpart — and the values' *derivations*
  differ.
- Also UNSUPPORTED in TokenLib (zero usage, as all rows).
- Smallest fix: state the finite-law analog formula in the record (or split
  the record into linear and finite-law candidates), and move the
  probe-existence hypotheses out of the definition's hypothesis list, since
  the number is defined for all `M, P` whether or not probes exist.

### #2 Oriented TV slack — UNSUPPORTED
Meaning as stated (#16 ledger): `(u−l)TV(p,q) − (E_p f − E_q f)`, TV =
half-L1.
- Text is exact. Orientation is pinned (oriented gap, not absolute), the
  nonnegativity hypothesis `l≤f≤u` is stated, the equality criterion is
  stated, and the falsifier explicitly forecloses the absolute-gap reading.
  The audit re-derived the diagnostics: slack 0 for `f=(3,1)`, 2 for the
  flip, `−1/2` for the out-of-interval `f=(4,1)` — all match the ledger and
  its `check.py`.
- Distinct from #6 (fixed-payoff slack vs a supremum over a utility class);
  the #17 README's distinction claim checks out against both formulas.
- Word-level neighbor only: catalog T089 ORDER-SLACK-AVERAGE uses "slack"
  for an ordered-prefix tariff in a submodular base — a different quantity,
  no split usage.
- Smallest fix: none to the text. To CONFIRMED it needs a TokenLib consumer
  (fix F6, §3).

### #3 Rank-local certificate arity — AMBIGUOUS
Meaning as stated (#16 ledger): `r(m−1)+1`, glossed in the hypotheses as the
"universal worst-case local test size".
- The pinned source (read-only spot-read, `GarblingNoisyLocal.lean` at
  `22740911`, line 203) proves an iff: a common garbling exists iff every
  local test of cardinality `finrank · (card Z − 1) + 1` passes. That pins
  reading (i): the *sufficient local-test cardinality appearing in the iff*.
  Reading (ii): the *exact worst-case minimum for every `(r,m)` — the
  gloss's natural reading — is supported in the record only at `(2,3)`
  (the family separating tolerance `3/5` on four-state restrictions from
  `2/3` on five). If some other `(r,m)` admitted a smaller universal size,
  the two readings would give different values for the symbol; the record
  does not say which it denotes.
- "Arity"/"certificate" vs the quantity itself (a test cardinality) is a
  second, smaller gloss gap in the same row.
- Smallest fix: one sentence scoping the gloss to the iff's local-test
  cardinality, or attach a general sharpness receipt covering all `(r,m)`;
  gloss "arity" as local test cardinality.

### #4 Observed threshold trace count — UNSUPPORTED
Meaning as stated (#16 ledger): `1 + |{f(s) : s∈S}|`.
- Formula, example and checker agree exactly: scores `(0,0,2,5)` give 4
  (three distinct values plus one), re-derived by this audit and by running
  the cohort `check.py`.
- One wording nit with a one-word fix: the name says "Observed" and the
  hypotheses say "observed traces only", but the `+1` is the upper-sentinel
  (all-false) trace at a threshold above the maximum score — realized by no
  observed score. The falsifier already discloses the sentinel construction
  for the empty population; the hypotheses should name it for the nonempty
  case too, so the prose stops appearing to exclude the term that makes the
  formula correct.
- TokenLib's own landed `Threshold` module (token robustness radii,
  `checks/ThresholdAudit.lean`) is a different concept; no conflict, noted
  for the dedup record.
- Smallest fix: the sentinel gloss above, plus a consumer (F6).

### #5 Least liquidity line — UNSUPPORTED (strongest anchor of the ten)
Meaning as stated (#16 ledger):
`min_{a,b,q feasible} max(0, max(f(a),f(b)) − K)`.
- External anchor is merged: AgriLib #27 merged 2026-12-29, and the three
  cited declarations are present on AgriLib `main` today (read-only check
  of `AgriLib/ReportCredit.lean`: `clears_exists` line 28, `clears_iff`
  line 93, `least_credit` line 108). The diagnostic (fees 4/6, gains 3/4,
  `K=5`, target `7/2`, least line `L=1`) re-derives exactly.
- Still UNSUPPORTED *in TokenLib*: no in-repo usage or consumer. This is
  the cheapest row to confirm — the mathematics is landed; only the
  TokenLib-side consumption is missing.
- Naming note: one quantity carries three names across the record —
  "Least liquidity line" (display), `least_liquidity` (alias), and the
  source's `least_credit` / TeX `\operatorname{lcred}`. They are co-located
  in one record, so no reader is misled today, but the record should state
  the equivalence explicitly before a second system cites one of the names.
- Smallest fix: state `least-liquidity ≡ AgriLib.Risk.least_credit` as an
  explicit alias note, plus a consumer (F6).

### #6 Normalized shortfall utility gap — UNSUPPORTED
Meaning as stated (#17 ledger): `max_t [E_e (t−y)₊ − E_d (t−x)₊]₊` over two
finite payoff laws.
- Text is exact: orientation is stated and consistent (the attaining knot
  `t=1` in the example is a payoff of the first law, as the hypotheses
  claim); the "normalized" in the name is cashed out by the stated
  1-Lipschitz utility class, and the falsifier correctly shows the utility
  characterization fails without it (`u(z)=2z` gives 2, not the certified
  1). Diagnostics re-derived by this audit and by the cohort checker.
- Distinct from #2 (see #2 above). Dedup note: the word "shortfall" is
  already used in this repo by catalog T043 POSITIVE-SUPPORT-SAFETY, for a
  one-law statement about expected target-miss shortfall — the same hinge
  shape in a different statement role. Not a duplicate and not a conflict,
  but the shared word should be cross-referenced before allocation, per the
  charter's distinct-semantics rule.
- Smallest fix: none to the text; a cross-reference line to T043, plus a
  consumer (F6).

### #7 Rectangular noise radius — UNSUPPORTED
Meaning as stated (#17 ledger): `Σⱼ |cⱼ| εⱼ` for interpolation coefficients
`c` and coordinate allowances `ε`.
- Text is exact: the rectangularity hypothesis is stated, the falsifier
  (coupled errors `e₁=e₂` with `c=(1,−1)` give true maximum 0, not 2)
  correctly marks the boundary, and the example attains the bound
  (`c=(2,−3)`, `ε=(1/2,1/3)`, value 2). Re-derived; checker passes.
- One structural nit: the third hypothesis introduces a *second* quantity
  (the weighted max-det basis's rank-times-tolerance bound) inside the same
  record. It is flagged as "related", but a skimming consumer could take it
  as part of the denotation. Mark it as a cross-reference, not a hypothesis
  of this symbol.
- Word-level neighbor: TokenLib's landed `Threshold.bestRadius` /
  `sharp_radius` use "radius" for token-robustness — different domain, no
  conflict, recorded for dedup completeness.
- Smallest fix: the cross-reference marking, plus a consumer (F6).

### #8 Stationary reward variance ceiling — UNSUPPORTED
Meaning as stated (#17 ledger): `((2−g)/g) · max_S μ(S)(1−μ(S))`.
- Text is exact: full-support stationarity, rewards in `[0,1]`, and the
  feasibility side condition `g(1−μ(i))≤1` are all stated; the falsifier
  (`g=2` on uniform three-state `μ` gives `4/3>1`) correctly marks where
  the attaining formula may not be applied. Example re-derived: split
  maximum `2/9`, factor `3` at `g=1/2`, ceiling `2/3`. Checker passes.
- No TokenLib near-neighbor uses this quantity (T086
  WEIGHTED-OCCUPATION-TAIL is an occupation-tail statement, different
  object).
- Smallest fix: none to the text; a consumer (F6).

### #9 Supported unit price set — AMBIGUOUS
Meaning as stated (#17 ledger): `{p∈ℝ : b≤p≤a}` **when `b≤a`**; output
described as a "closed real interval".
- The crossed case is unspecified, and the gap is inherited from the
  source. Read-only spot-read of `AdditiveTradePrices.lean` at `ab5f1fd`:
  `unitPrice_iff` (line 59) is stated only under the hypothesis
  `(hba : bid ≤ ask)`, and `crossedQuotes_noPrice` (line 97) proves that a
  specific crossed market admits no respecting valuation — neither states
  what `supported_unit_prices(5,3)` *is*. Two readings with different
  consequences for any implementing consumer: (i) the set-builder reading,
  under which crossed quotes denote `∅`; (ii) a partial reading, suggested
  by the ledger's conditional "when `b≤a`" and its falsifier's "no
  ordinary support interval exists", under which the symbol is undefined
  for `b>a`. The record must choose; today it doesn't.
- Smallest fix: one clause — either "for `b>a` the set is empty" (which
  matches the non-existence theorem) or "the symbol is partial and takes
  only uncrossed quotes". Plus a consumer (F6) after the fix.

### #10 Quadratic moment loss ambiguity cap — AMBIGUOUS
Meaning as stated (#17 ledger): `M/4`, with alias
`quadratic_moment_ambiguity_cap(M)`.
- The value is correct *under the record's hypotheses* — eigenvalues in
  `{0}∪[1/2,3/2]`, common spectral mass `M`, common first and second
  moments — and the audit re-derived the sharp example (mass 1, moments
  `3/4, 3/4`, losses `1` vs `3/4`, gap `1/4 = M/4`; checker passes).
- The defect is in the signature: every other candidate's alias carries
  the objects its hypotheses constrain (`(M,P)`, `(p,q,f,l,u)`, `(μ,g)`,
  …). This alias carries only `M`, dropping `w`, `v` and the spectrum —
  the very objects the band hypothesis constrains. Two ledger pairs with
  the same mass `M` but spectra outside the band have a different cap, yet
  the symbol as aliased returns `M/4` for both. A consumer reading the
  signature alone will over-apply it.
- Smallest fix: put the applicability conditions in the meaning line or
  the signature — e.g. "for ledgers on a spectrum in `{0}∪[1/2,3/2]` with
  common mass `M` and common first two moments, the cap is `M/4`" — or
  parameterize the alias by the band. Plus a consumer (F6) after the fix.
- Dedup note: catalog T050 COUPLING-AMBIGUITY names the genus (quantities
  varying across compatible laws); this candidate is a sharp cap for one
  spectral instance. Distinct, cross-reference-worthy, not a duplicate.

## 3. Fix / retire list

**Retire: none.** Every row has a pinned external anchor, an exact typed
definition, a passing diagnostic and a falsifier. The set's weakness is
consumption and four wording/scope defects — not dead concepts. Retiring
any row on this evidence would discard verified mathematics for a process
gap.

- **F1 (#1)** — write the finite-law analog formula into the record or
  split the candidate; move probe-existence hypotheses off the definition.
- **F2 (#3)** — scope the "worst-case" gloss to the iff's local-test
  cardinality, or attach a general `(r,m)` sharpness receipt; gloss
  "arity" as test cardinality.
- **F3 (#9)** — one clause fixing the crossed-quote denotation (`∅` or
  explicitly partial).
- **F4 (#10)** — carry the spectral band and common-moment conditions in
  the signature/meaning line, not only in the hypothesis list.
- **F5 (minor glosses: #4, #5, #7)** — name the upper-sentinel trace in
  #4's hypotheses; state the `least-liquidity ≡ least_credit` equivalence
  in #5's record; mark #7's max-det bound as a cross-reference.
- **F6 (all ten rows)** — land at least one TokenLib-side consumer per
  surviving candidate: a registry entry, gallery, catalog cross-reference
  or checked artifact in this repo that resolves the candidate ID and
  depends on the meaning as stated. Without F6 no row can reach CONFIRMED
  under the repo's standard, however good its external anchor is.
- **F7 (process, all ten rows)** — run the charter's own pre-allocation
  gates and record the results per row: collision check against Symbols
  #001 and the current font manifest, orthographic noncollision, and
  semantic deduplication against `docs/tokens.json`. Both PRs explicitly
  defer the #001 check ("separate from the #001 release"; "#001 lane is
  excluded pending separate handoff and semantic deduplication"), so as of
  this audit the charter gate is **unrun for all ten**. This audit
  performed the tokens.json half of the dedup (§4); the #001/font half
  remains open.

## 4. Consistency and dedup checks performed

- **Within and across cohorts:** all 10 IDs, display names, sketches, ASCII
  aliases and TeX aliases are pairwise distinct (verified programmatically
  over both `candidates.json` files); all ten records carry
  `unicode_codepoint: null` and `tokenizer_id: null`, as the charter
  requires of unallocated proposals.
- **Diagnostics:** both cohorts' `check.py` suites were executed by this
  audit against the PR branches and pass (`5 unallocated proposals … exact
  diagnostic arithmetic passed`; `5 additional unallocated proposals …
  passed`). The audit additionally re-derived by hand the diagnostics for
  #2, #5, #6, #8 and #10. This validates the ledgers' *arithmetic*, not
  their Lean anchors (no build was run).
- **Mutual consistency:** the two distinction claims the #17 README makes
  — #6 distinct from #2, #7 distinct from #1 — were checked against the
  formulas and hold. No two candidates denote the same quantity.
- **Against the landed catalog:** all 103 entries of `docs/tokens.json`
  were screened for semantic overlap. No duplicates. Near-neighbors,
  each verified distinct: T005 FIBERCLASH and T049 NUISANCE-ANNIHILATOR
  (identification criteria, vs #1's probe *count*), T014 CUTDEFICIT (a
  Hall-type allocation deficit, vs #1), T089 ORDER-SLACK-AVERAGE (vs #2),
  T043 POSITIVE-SUPPORT-SAFETY (vs #6), T041 JOINT-SCARCITY-SUPPORT
  (supporting prices in an optimization, vs #9's bid/ask interval), T050
  COUPLING-AMBIGUITY (vs #10).
- **The 50/100 framing:** `catalog/CALIBRATION.md` shows the repo's actual
  50/100 gate belongs to the `docs/tokens.json` catalog, which already
  passed both gates (100 unique IDs/labels at 100; 103 entries on `main`
  today). PR #17's `quality_ledger` borrows those gate numbers
  (`target: 100`, `first_review_gate: 50`) for the separate candidate
  ledger. The candidate ledger therefore needs its *own* gate criteria —
  it is not ten steps along the catalog's completed road.

## 5. Scale recommendation

**Ready only after named fixes. Do not grow the candidate ledger toward
50 yet, and do not shrink it.**

- Growing now would scale the exact failure the 50-gate exists to catch:
  at 10 candidates the confirmation rate is 0/10 — not because the
  mathematics is weak (nine anchors are live MathEconLib PRs with proof
  receipts, one is merged in AgriLib, all diagnostics pass), but because
  *nothing in this repo consumes any of them* and the charter's own
  pre-allocation gates (F7) have never been run. Forty more proposals in
  the same state would be a larger pile of the same gap, and the four
  AMBIGUOUS rows' fixes would have to be applied retroactively across a
  bigger ledger.
- Shrinking is equally unwarranted: 0 CONFLICTED, 0 retire-worthy rows.
- Path to scale, in order: (1) apply F1–F5 to the two ledgers; (2) run F7
  and record it per row; (3) land F6 consumers for the ten — #5 first,
  since its anchor is already merged; (4) re-audit: the set is ready to
  grow when at least the fixed rows carry an in-repo consumer and the
  dedup record is complete; (5) thereafter grow in cohorts of five under
  the same per-row standard (typed definition, exact diagnostic,
  falsifier, pinned anchor, recorded dedup), with the next gate defined
  over *consumed* candidates — e.g. 25 consumed before any 50 count is
  claimed for this ledger.

## Appendix — what this audit did not do

No Lean compilation, no proof replay, no re-verification of any anchor's
theorems; anchor states are live PR states as of 2026-12-31 plus three
read-only source spot-reads (AgriLib `ReportCredit.lean` on `main`;
`AdditiveTradePrices.lean` at `ab5f1fd`; `GarblingNoisyLocal.lean` at
`22740911`). No comments were made on PRs #16/#17; this document is the
record. AI-assisted.
