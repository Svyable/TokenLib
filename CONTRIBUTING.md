# Contributing to TokenLib

TokenLib is a proposed semantic dictionary and a small Lean library for typed meanings and finite interactions. **A semantic identifier is not an LLM tokenizer ID.** A proposed label, an example, an elaborated definition, a theorem, a kernel replay, a model experiment and independent adoption are distinct evidence levels. No name or score implies novelty or intrinsic model weight.

**Character Atlas** · [Inspect text](https://svyable.github.io/TokenLib/atlas.html#inspect) · [Explore Unicode and token IDs](https://svyable.github.io/TokenLib/atlas.html#browse) · [Compare token counts](https://svyable.github.io/TokenLib/atlas.html#map) · [Invent a symbol](https://svyable.github.io/TokenLib/atlas.html#studio)

[Public contributor tasks](https://svyable.github.io/TokenLib/contribute.html) · [Task page source](docs/contribute.html) · [Dictionary and interaction lab](https://svyable.github.io/TokenLib/) · [Lightcone research cohort](https://svyable.github.io/lightcone/elements/cohort/) · [Field Desk](https://svyable.github.io/lightcone/libs/field/)

## Completed roadmap work

V15–V19 have [native implementations](https://github.com/Svyable/TokenLib/pull/6). Further results on [adaptive policies](https://github.com/Svyable/TokenLib/pull/7) and [binary queries](https://github.com/Svyable/TokenLib/pull/8) are linked in [Query Lab](https://svyable.github.io/TokenLib/query.html). For a new contribution, audit an assumption or supply a different counterexample. Keep the distinction between independent coefficient intervals, correlated families and independent errors on coalition values.

## Choose a bounded contribution

Read the [seed sources](SEED-SOURCES.md), [calibration note](catalog/CALIBRATION.md) and [current native source](TokenLib/Semantics/). Find one task, inspect open PRs and coordinate in an existing relevant discussion if needed. Claim-first is advisory, not a reservation or permission to publish. Do not open an issue per task, or duplicate an active proof. The 20 work items on the contributor page are tasks, not 20 newly verified concepts.

- **Editorial and documentation:** improve one existing entry, flag a semantic conflict, reproduce an example and falsifier, or add an exact provenance link. No Lean installation required. Keep the founding 100 IDs and their meanings intact; propose an explicit correction/alias rather than silently changing or reusing an identifier. Preserve the three later scoped proposals T101–T103.
- **Interface and reproducibility:** test a dictionary/interaction-lab user flow on narrow mobile and desktop, make one bounded improvement with a regression, or reproduce a pinned character/tokenizer experiment. Distinguish UTF-8 bytes, scalar values, grapheme clusters, lexical kinds, model-token IDs and semantic names. A tokenizer experiment requires implementation/version, exact vocabulary/rank data, input encoding and special-token/normalization policy.
- **Lean:** use the actual native typed `SemanticToken`, `TripleContext`, `checkTrilock_iff`, positional `finiteWeight`, `OrderInvariant`, `SupportInvariant`, `supportWeight`, `NullRole` and reconstruction APIs where appropriate. Read existing theorems first; T101–T103 already have the set/position sign and grouping, null-role iff and two-sided reconstruction results. Do not reprove these just to count them again. Propose precise statement, assumptions, native consumer, attaining example or falsifier; distinguish classical mathematics from new formalization and do not infer novelty.

## Character Atlas

Use Node.js 22 with npm, Python 3 and curl. From the repository root, install the locked dependency and generate the static assets in `docs/data/`. The build downloads the pinned Unicode files and verifies their hashes. Serve the result over HTTP so the browser can load the worker and WebAssembly.

```sh
npm ci --ignore-scripts --no-audit --no-fund
npm run build
npm test
python3 -m http.server 4173 --bind 127.0.0.1 --directory docs
```

Open [the local inspector](http://127.0.0.1:4173/atlas.html#inspect). Check `A👩‍🔬!` at six and nine tokens per encoding. The shared stream cut should advance from byte offset 1 to 12. Record the browser version for normalization comparisons. A browser may use different Unicode data.

Keep the [Unicode 18.0.0 pins and Unicode License v3](scripts/unicode-sources.json) and the [tiktoken 1.0.22 MIT notice](docs/tiktoken-LICENSE.txt) with their respective assets. The [tokenizer build](scripts/build_tokenizers.mjs) reconstructs the rank files and checks their SHA-256 digests. The files contain 199,998 ordinary `o200k_base` entries and 100,256 ordinary `cl100k_base` entries. The build writes the hashes and special-token maps to `docs/data/tokenizers.json`. Leave generated files out of commits.

The [map builder](scripts/build_costs.mjs) checks every round trip, then compares singleton coverage against the reverse inventory. Reproduce every scalar and emoji cost independently with Python 3 in a temporary environment after the build.

```sh
python3 -m venv /tmp/tokenlib-replay
/tmp/tokenlib-replay/bin/python -m pip install tiktoken==0.12.0
/tmp/tokenlib-replay/bin/python scripts/replay_costs.py
```

The Python package may fetch both official rank files on the first run. The packed scalar file uses one byte per position, with the `o200k_base` count in the high nibble, `cl100k_base` in the low nibble and zero for surrogates. Emoji costs are indexed by Unicode emoji list order and can exceed four bits.

For proof changes, pair the browser regression with the corresponding Lean controls for [scalar reads](TokenLibTest/ScalarAtlas.lean), [shared cuts](TokenLibTest/TokenBoundaries.lean) or [reversible macros](TokenLibTest/TokenExtension.lean). Run the native checks below.

## Native checks

For dictionary and Query Lab changes, run the lightweight checks with Node.js 22 and serve the site with Python 3.

```sh
node --test scripts/catalog.test.mjs docs/tests/math.cjs
node --check docs/app.js
node --check docs/query.js
python3 -m http.server 4173 --directory docs
```

Open http://127.0.0.1:4173/ and try dictionary search, categories, T101–T103's exact source links and decimal interaction lab. The interaction calculator uses exact fixed-scale integers on the accepted input domain; its examples are not Lean proof receipts. Open `/contribute.html` to see the task page. Check keyboard controls, narrow mobile, and error handling; state which actual checks were unrun.

For native mathematical changes, install the exact Lean 4.36.0 toolchain from `lean-toolchain` and run:

```sh
bash checks/verify.sh
```

This uses the library/test umbrella, warning-fatal source checks, named standard-only axiom audit and separate independent module replays. No Mathlib dependency. Do not start expensive duplicate builds just for documentation. Source-only diagrams and arithmetic regressions are useful but do not replace those proof gates. No `sorry`, `admit`, custom axiom or untrusted native-decision escape.

## Evidence, contributions and licenses

A PR should be narrow, explain its exact target/verified check, include a falsifier or boundary and source provenance, disclose AI assistance where used, and identify any remaining unverified part. Human review of semantic examples and typed claims is welcome. Keep private data out; use public/synthetic examples. Avoid claims that every LLM shares one tokenization, universal compression ratios, causal independence or learned weights merely because a finite supplied valuation has an interaction coefficient.

TokenLib original source/site code is 0BSD and newly authored documentation/data/artwork CC0-1.0; see [LibLicense](LIBLICENSE.md). Unicode data and third-party libraries retain their own terms. Source ideas and classical facts can be credited without copying unlicensed implementations, protected text or assets. Exact source links are not an authorship or priority assertion.

### Current pinned orientation

At `7beb0f66c6c8bb5f217063c23973ddd2aed2763e`, `docs/tokens.json` contains 103 proposed semantic entries (100 founding IDs preserved; T101–T103 are scoped proposals with named exact Lean receipts). The [existing extension verification](https://github.com/Svyable/TokenLib/actions/runs/52431531174/job/162191990003) covered 116 named audit declarations and seven module replays at its exact source revision, not all 103 entries as proved. The latest merged support/position batch is separately evidenced in [TokenLib PR #3](https://github.com/Svyable/TokenLib/pull/3); its exact native PR-head check at `36269123d68765095e4be8f761b2ef45341f6437` passed [here](https://github.com/Svyable/TokenLib/actions/runs/52431867993/job/162193118930). No entry, score or intrinsic weight changes in this guide.
