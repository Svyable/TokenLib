# Three replayable experiments in Notation Lab

The [Lab](https://svyable.github.io/TokenLib/notation.html) displays browser computations. Use a local Lean 4.36.0 checkout to replay an export independently. Inputs are treated as data. No user strings become Lean source.

```sh
npm ci --ignore-scripts --no-audit --no-fund
lake build TokenLib
node checks/replay-lexicon.cjs TokenLib-BPE.json
node checks/replay-lexicon.cjs TokenLib-Math.json
node checks/replay-lexicon.cjs TokenLib-Invent.json
```

A BPE replay optionally takes a second argument containing the original UTF-8 bytes. Each export embeds its source. Retain independent originals for provenance. Textareas can normalize line endings. Tokens from different experiments occupy separate namespaces.

## 1. Ranked BPE

[VerifiedBPE.lean](../TokenLib/Semantics/VerifiedBPE.lean) gives an executable encoder and a separate relational specification. A segment has a direct hit if the full byte string is a ranked entry. Otherwise the seed consists of individual bytes. Each merge must win against **every** eligible adjacent concatenation at its current position. Lower rank wins and a tie goes to the leftmost index. The last state has no eligible adjacent pair. This is the ordinary mergeable-byte policy used for this experiment. See [tiktoken core](https://github.com/openai/tiktoken/blob/main/src/lib.rs).

| Result | Guarantee |
| --- | --- |
| `verify_iff`, `no_skipped_pair` | The trace realizes the ranked policy, including competition from pairs omitted by a claimant. |
| `tableOK_iff`, `table_total` | A successful inventory check establishes rank/byte agreement, the inverse, and coverage of all singleton bytes. Every byte input has an accepted result. |
| `every_partition`, `fixed_partition_unique` | Each partition into nonempty segments has exactly one valid trace under a checked table. |
| `verified_segments_sound`, `ids_identify_source` | Accepted segments cover and decode to the precise input. Equal final IDs for the same vocabulary determine the same Unicode string, even with different segmenters. |

The `TokenLib.BPE.1` packet contains `source` and a `models` object. Each named array contains segments with `text`, `moves` (pairs of zero-based current index and rank), and final `ids`. A direct hit uses zero moves. Empty input uses empty arrays. In `o200k_base`, `xᵢ²` yields `87 157 113 95 13848`. In this context the subscript alone occupies three IDs. Individual byte pieces may break a UTF-8 scalar.

The [runner](../checks/replay-lexicon.cjs) reconstructs 199,998 and 100,256 ordinary ranks from npm `tiktoken@1.0.22`. [Build pins](../scripts/build_tokenizers.mjs) cover the official rank file digests. Lean loads one length byte followed by the exact raw bytes per rank and checks the full forward and reverse tables. JavaScript also compares the flattened IDs with the pinned ordinary encoder. No special tokens or chat templates apply. Host Unicode versions may affect regex boundaries. The browser withholds a packet on an ID mismatch. The formal theorem is conditional on the supplied partition and table. Different partitions can have the same IDs. Regex equivalence, npm provenance, JSON parsing and the browser runtime are outside the theorem.

## 2. Spelling recovery and observation preservation

[The abstract criterion](../TokenLib/Semantics/MathCompression.lean) `factors_iff` handles a family of observations indexed by context. An observation can be recovered from a common label exactly when any two inputs with that label agree in every requested context. Applications choose what must be preserved. For example, an observer that reads the exact source distinguishes `x²` from `x^{2}`.

[The concrete convention](../TokenLib/Semantics/MathSpelling.lean) recognizes 83 symbol families and 368 script mappings on complete [lexer](notation-v1.md) boundaries. It tries spans of four, two and one source tokens in that order. Unknown tokens carry their original spelling. A control word such as `\alphax` stays intact. A comment stays intact. No expansion or normalization is assumed. An isolated modifier letter could be phonetic. Use shared readings only where the convention is appropriate.

Each ordered label has a nonempty menu. Number its alternatives from zero and take the first position as the least significant digit. For fixed labels with menu lengths r₁,…,rₙ, the number of states is exactly the product of the lengths. `metadata_iff` gives necessity and sufficiency for preserving **all independent choices of marked pieces**. A flat string can re-lex differently across boundaries. This counting claim concerns the marked sequence. The decoder knows the labels, order and menus. Dictionary costs, labels, serialization and the original included for replay are excluded from the bit count.

For `x²`, `x^2` and `x^{2}` the labels are [`x`, `²`] and the ranks are 0, 1 and 2. With 82 such independent three-way positions, 129 fixed bits fail and 130 suffice. `exact_source` proves recovery for every Lean string using typed keys. `TokenLib.Math.1` carries two rows with `source`, ordered `heads`, and decimal strings `rank` and `capacity`. `same` compares the ordered arrays. `checkPacket_sound` guarantees that a passing wire row recovers its exact original from just its heads and rank.

## 3. A global optimum for vocabulary invention

[VocabularyDesign.lean](../TokenLib/Semantics/VocabularyDesign.lean) minimizes the total number of output symbols across rows. A literal and an invented ID each cost one. Every ID expands to a fixed nonempty phrase. Row boundaries are known. Storage, training, generalization and runtime have no price in this objective.

The proof reduces arbitrary reversible competing books and parses to distinct contiguous substrings of length at least two that occur inside a row. It uses the [optimal parser](../TokenLib/Semantics/TokenExtension.lean) and a finite subset search. `invent_valid` proves losslessness. `invent_optimal` and `attainable_iff` prove global optimality and the exact feasibility threshold. Ties favor smaller dictionaries, then earlier entries in row, start and length order.

On the rows `aaaa`, `aaab`, `aaba` and `abaa` the one-slot optimum is uniquely `aa`. Keeping that choice requires at least nine symbols with two slots. The pair `aaa` and `aba` uses eight. [The counterexample](../TokenLibTest/VocabularyDesign.lean) rules out seven symbols for **any** reversible two-entry book and parse. Repeating the corpus n times gives an additive penalty of at least n for keeping that first choice.

`TokenLib.Invent.1` includes `rows`, `slots`, the ordered `dictionary` and symbol `count`. Lean reruns the search. The illustrated parse and the comparison with a frozen choice are browser aids. The UI and file checker cap the search at 12 rows, 64 total scalars, three slots, 96 candidates and 4,000 subsets. The BPE and spelling checkers allow 512 UTF-8 bytes per source. These limits bound interactive work. The theorems have no such size limits.

## Reproduce the checks

Run `bash checks/verify.sh` for Lean builds, cross-language fixtures including invalid traces, named axiom audits and separate `leanchecker` runs. Run `npm run build && npm test` for the Unicode tables, both complete rank inventories, isolated scalar comparisons, all [locale exemplars](languages.md) and browser logic. Run `python3 scripts/mobile_site_test.py docs` with Chrome and Playwright for interaction tests. The published language data, model metadata and glyph rendering are separate from formal proof of exact recovery.
