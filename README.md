# TokenLib

**Webster’s for AI — with explicit types, composition, provenance and verification.**

TokenLib is an open dictionary of reusable knowledge tokens. A semantic token is a stable identifier plus a precise meaning in a supplied context, not necessarily one ID in an existing LLM tokenizer. New identifiers should express testable concepts, not simply rename familiar words or claim mathematical priority.

**[Symbol Workshop](https://svyable.github.io/TokenLib/workshop.html)** · Compose across writing systems, inspect the bytes behind a grapheme, compare token IDs and export a [Lean-checkable ASCII spelling](design/portable.md). Try `π` beside the seven characters `\u{3C0}`, then give slot 82 two different roles. The tagged format recovers exactly which occurrence was a private symbol and which was ordinary text.

**Character Atlas** · [Inspect text](https://svyable.github.io/TokenLib/atlas.html#inspect) · [Explore Unicode and token IDs](https://svyable.github.io/TokenLib/atlas.html#browse) · [Compare token counts](https://svyable.github.io/TokenLib/atlas.html#map) · [Invent a symbol](https://svyable.github.io/TokenLib/atlas.html#studio)

Try `A👩‍🔬!` with a budget of six tokens per encoding. The longest whole-grapheme prefix keeps `A👩‍🔬` in `o200k_base` and only `A` in `cl100k_base`. Raise the budget to nine and both can keep the scientist. [See the exact byte cuts](TokenLibTest/TokenBoundaries.lean).

[Open Query Lab](https://svyable.github.io/TokenLib/query.html) · [Explore the sharp binary separation](https://svyable.github.io/TokenLib/query.html#cutoff)

Compare up to 4,096 priced plans, recover multiple totals and export the two supporting tables. The browser uses exact integers. Its synthetic controls are separate from the Lean verification of the underlying theorems.

## [Notation Lab](https://svyable.github.io/TokenLib/notation.html)

Try `\alpha_i²`, switch between plain text and the LaTeX subset, then export a certificate. In LaTeX mode the four TokenLib v1 IDs are `1114132 95 105 178`. Decode them without the source. Compare the independent model counts and open Character Atlas to see which bytes those models actually group.

| Source | TokenLib v1 IDs | What survives |
|---|---|---|
| `x²` | `120 178` | The encoded superscript |
| `x^2` | `120 94 50` | The caret and a single argument |
| `x^{2}` | `120 94 123 50 125` | Both braces as well |
| `H₂O` | `72 8322 79` | The literal subscript |

[Lean proves](TokenLib/Semantics/NotationIds.lean) that every scalar sequence round-trips and that a certificate passes exactly for the canonical trace and ID stream in its declared mode. Append the path to an independent UTF-8 file to check the source bytes too.

```sh
lake build TokenLib
lake env lean --run checks/ReplayNotation.lean TokenLib-Notation.json
```

The reversible [script converter](TokenLib/Semantics/ScriptCodec.lean) covers 68 subscript and 300 superscript pairs. Flattening a run of n script characters can cost exactly n bits in the worst case, even when the baseline is known. Every one of the 2ⁿ choices of ₂ versus ² produces the same baseline. The proof gives a matching recovery procedure for every supported run.

Browse 406 contextual [Geek to Me](https://github.com/Svyable/geek-to-me/tree/ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5) records, seven keyboards, 29 equations with 134 annotated parts and ten Lean input hints. These readings are editorial. The tokenizer preserves spelling without evaluating TeX. [Format, proof scope and reproduction](design/notation-v1.md) · [Propose a notation](https://svyable.github.io/TokenLib/propose.html)

### [Three experiments with Lean replay](design/lexicon.md)

- [Trace BPE](https://svyable.github.io/TokenLib/notation.html#bpe) follows every ranked byte merge in two pinned vocabularies. Lean checks the complete rank tables and the trace under supplied segment boundaries. The runner cross-checks ordinary IDs with tiktoken.
- [Compress math](https://svyable.github.io/TokenLib/notation.html#compression) recovers the exact spelling using 451 shared labels and a mixed-radix index. Lean proves the sharp number of states needed when all choices are independent.
- [Invent tokens](https://svyable.github.io/TokenLib/notation.html#invention) finds a globally optimal dictionary for a bounded corpus and slot budget. One example drops from 16 to 8 symbols. Retaining the best first choice costs at least 9. Storage for the dictionary is excluded.
- [Languages and scripts](https://svyable.github.io/TokenLib/notation.html#languages) distinguishes 7,924 registered language subtags, 656 exemplar locales and 177 Unicode script values. Filter any inventory by single-token coverage, then inspect its bytes. [Sources, limitations and gaps](design/languages.md)

Export a trace, spelling pair or optimum, then run the matching file through the checker.

```sh
npm ci --ignore-scripts
lake build TokenLib
node checks/replay-lexicon.cjs file.json
```

## Character Atlas

Inspect aligns graphemes, Unicode scalars, UTF-8 bytes and two token streams in your browser. Export a JSON trace or compare keeping the original tokens with re-encoding a prefix. The inspector accepts up to 4,096 UTF-16 units. To compare re-encoded prefixes, use at most 100 graphemes and 500 UTF-16 units. Counts cover ordinary text without chat formatting or special-token interpretation.

Explore searches Unicode 18.0, emoji sequences and both vocabularies. Invent lets you sketch a glyph, choose a private-use slot, export examples and simulate replacing an exact run of IDs with one tagged symbol. Savings count symbols only. The simulation leaves deployed vocabularies unchanged and says nothing about model comprehension.

Lean proves [strict UTF-16 reads and the 137,468-slot bijection](TokenLib/Semantics/ScalarAtlas.lean), [optimal shared cuts for supplied byte streams](TokenLib/Semantics/TokenBoundaries.lean) and [shortest reversible macro encodings and lossless pruning](TokenLib/Semantics/TokenExtension.lean). The browser implementation, segmentation and vocabulary data have separate tests. [Build locally and check the data pins and licenses](CONTRIBUTING.md#character-atlas).

### A complete scan of isolated inputs

Of the 1,112,064 Unicode scalar values, **1,353** take exactly one token in both encodings, **3,911** only in `o200k_base`, and **3** only in `cl100k_base`. Those three are `₀`, `₁` and `⟩`. The scan includes unassigned positions. Of the 3,972 Unicode emoji entries including components, 25 take a single token in `o200k_base` and zero in `cl100k_base`. These are unweighted counts of distinct inputs. Frequency in real text and meaning require separate evidence.

[Open the matrix](https://svyable.github.io/TokenLib/atlas.html#map) and tap any cell to inspect the exact strings. [VocabularyCapacity](TokenLib/Semantics/VocabularyCapacity.lean) proves that for a finite collection of distinct inputs with nonempty, reversible encodings, split inputs number at least the input count minus the available singleton IDs. Equality holds exactly when every available ID is attained as a singleton. Applying the bound to real tables depends on the separately tested inventory and encoding assumptions.

## Four layers

1. Lexical tokens: language grammar, identifiers, operators and syntax.
2. Model tokens: pinned tokenizer artifact, token ID, byte or string representation, segmentation and decoding.
3. Semantic tokens: named concepts, typed definitions and checked examples.
4. Compound tokens: weighted finite subsets, with pair, triple and higher-order interactions that may depend on context.

First proposed semantic token: **TRILOCK**. A Boolean target is attained by exactly the union of three distinct available objects; no proper subset attains it. The more general finite-set interaction model uses the classical Möbius transform, not a claimed new theorem. The exact Boolean example and typed Lean implementation are in the checked founding modules. We distinguish proposed identifiers, published references, def/lemma elaboration, independent kernel replay, exact-head CI and actual independent adoption. A name is not proof, and a verified proof is not a claim of human priority or LLM vocabulary membership.

## 50/100 founding sequence

The first contribution is a single curated pull request containing 100 proposed concepts. Calibrate at 50: definition precision, duplicate elimination, plausible example and falsifier, prior-art credit, source links, coherent composition and honest evidence. Then expand to 100. A proposed catalog entry is not a new theorem or a formal Lean declaration. Only exact compiled and replayed proofs may be called verified.

[Public contribution roadmap](https://svyable.github.io/TokenLib/contribute.html) · [Contributing](CONTRIBUTING.md) · [Seed sources](SEED-SOURCES.md) · [LibLicense](LIBLICENSE.md) · [LibLib](https://github.com/Svyable/LibLib) · [Snowball](https://github.com/Svyable/snowball) · [Lightcone](https://github.com/Svyable/lightcone)

## Set/position interaction extension

The founding 100 proposed entries remain intact. The next three proposed entries T101–T103 distinguish positional duplicate signs, null roles, and two-sided reconstruction. Their finite algebra source is `TokenLib/Semantics/SetPositionalSeam.lean` and `TokenLib/Semantics/InteractionAudit.lean`; checked synthetic controls are in `TokenLibTest/SetPositionalSeam.lean`. The executable support-equivalence helper is a typed `SemanticToken`. It is not an LLM tokenizer ID.

The checkable boundary is that support invariance (not merely order invariance) is required for the duplicate sign formula. Positional reconstruction retains all occurrences; grouping by support restores exactly one distinct-symbol coefficient per contained support, and zero for an absent support. The null-role criterion requires order invariance only in its forward direction, while two-sided reconstruction itself requires neither assumption. These are classical inclusion–exclusion mechanisms on supplied integer valuations, not claims of novelty or intrinsic token weights. See `checks/verify.sh` for native compilation, named axiom audits and independent replay. The [pinned extension receipt](https://github.com/Svyable/TokenLib/actions/runs/52431531174/job/162191990003) covers the exact source revision linked in T101–T103.

## Contribute without Lean

The [public roadmap](https://svyable.github.io/TokenLib/contribute.html) has 20 concrete tasks spanning editorial precision, provenance, accessible dictionary/interaction-lab testing, reproducible representation experiments and narrowly scoped native theorem clients. Start with [CONTRIBUTING.md](CONTRIBUTING.md); review active work, choose a bounded contribution and include a checkable example and falsifier. These tasks are not extra proposed semantic labels or completed proofs. The [Lightcone research cohort](https://svyable.github.io/lightcone/elements/cohort/) and [Field Desk](https://svyable.github.io/lightcone/libs/field/) describe separate work and browser instruments.

## How much information can we discard?

| Question | Lean result | Boundary test |
|---|---|---|
| [V16 · Omit interactions](TokenLib/Semantics/Sparse.lean) | Exact signed error, attainable endpoints and optimal integer tolerance | [A hidden three-part assembly and a gap between attainable totals](TokenLibTest/Sparse.lean) |
| [V17 · Merge labels](TokenLib/Semantics/Transport.lean) | A merge preserves a valuation iff colliding symbols are interchangeable in every two-sided context. The same criterion holds for its full positional interaction table. | [Two roles collapsing into one can destroy minimality](TokenLibTest/Transport.lean) |
| [V18 · Prune prefix costs](TokenLib/Semantics/PrefixBudget.lean) | A subtable answers every budget exactly iff it keeps all positive offsets that win at their own cost. Zero is the fallback. | [Synthetic grapheme cuts and a cheaper longer prefix](TokenLibTest/PrefixBudget.lean) |
| [V15 / V19 · Check a target under error](TokenLib/Semantics/Threshold.lean) | Compose two typed checks to decide robustness. With proper maximum P, full value F and integer radius r, the target range is P + r < t ≤ F − r. | [A negative raw coefficient and a unit threshold coefficient](TokenLibTest/Threshold.lean) |

Supply inclusive integer bounds on each interaction coefficient of an ordered sublist. Set equal bounds for exact observations. Sum each endpoint over positional choices to get L and U. Both totals are attainable by reversing the interaction transform. The integer midpoint minimizes worst-case absolute error, with optimal radius ⌈(U − L)/2⌉. A threshold is guaranteed through L and possible through U. These statements assume no cross-coefficient constraints.

For three copies of a symbol with a single unknown singleton coefficient in [0, 5] and all other coefficients zero, the extrema are 0 and 15. The optimal radius is 8. A total of 1 is impossible because the same key contributes three times.

The prefix example supplies scalar boundaries explicitly. The robustness result concerns independent errors on coalition values, a different uncertainty model from coefficient bounds. No learned tokenizer, empirical weight or new dictionary ID is assumed. Run `bash checks/verify.sh` for the build, named axiom audits and independent module replays.

## When does adaptive measurement help?

[Decision trees and fixed plans](TokenLib/Semantics/Acquisition.lean) · [Two versus three queries](TokenLib/Semantics/Correlated.lean) · [Finite checker](TokenLibTest/Acquisition.lean)

Consider a deterministic policy that reads individual interaction coefficients and estimates one or many positional totals. A restriction on the sequence of keys may encode costs, ordering or availability. Every coefficient varies independently inside a supplied closed integer interval. In this setting **adaptivity cannot improve worst-case error**.

For a fixed query plan, sum all unread interval widths on each requested list, counting positional multiplicity. A tolerance of t integer units is feasible exactly when the resulting width is at most 2t on that list. One plan must pass for every requested list. The theorem `adaptive_iff_fixed` proves the same test necessary for *any* successful adaptive tree. Follow the tree on the lower endpoint table and raise all unread keys to their upper bounds. Those answers lead to the very same leaf, so the two totals must both fit. Conversely, the fixed plan followed by integer midpoint decoding attains the guarantee.

**Dependence changes the answer.** A four-world example has a routing bit and one active payload. Reading the route and the selected payload recovers the total exactly. Every fixed plan needs three keys, even with an arbitrary decoder. This is a deterministic worst-case statement about exact coefficient queries. It does not cover noisy measurements, randomization or expected cost.

[Multiplicity](TokenLib/Semantics/Multiplicity.lean) expresses the sum for a sparse table as a dot product of increasing subsequence counts with signed coefficients. Count embeddings by skipping a position or consuming it when the next key symbol matches. This permits a dynamic program without materializing every positional subset.

## Sharp binary query separation

[Uniform upper bound and attaining family](TokenLib/Semantics/BinaryQueries.lean) · [Three- and twenty-question controls](TokenLibTest/BinaryQueries.lean)

Assume every coefficient reply is zero or one and every read costs one. Collecting both branches of a deterministic depth-d policy yields a fixed list of at most **2ᵈ − 1** keys that reproduces every output. This is sharp even for one total.

For n = 2ᵈ − 1, a hidden cutoff m ranges from 0 to n. The singleton coefficient at index i is one exactly when i < m. Every other coefficient vanishes. The positional total on the n distinct indices is m. Binary search takes d adaptive queries. Any fixed list omitting index i cannot tell cutoffs i and i+1 apart. Reading all n singleton coefficients is necessary and sufficient, even when other keys can also be queried. The converse depth bound follows by applying the same obstruction to the flattened tree.

At d = 20 this gives 20 versus 1,048,575 queries. This is an exact decision-tree bound on a correlated synthetic family. The construction uses ordinary binary search and a counting argument. It makes no experimental speed claim.
