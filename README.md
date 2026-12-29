# TokenLib

**Webster’s for AI — with explicit types, composition, provenance and verification.**

TokenLib is an open dictionary of reusable knowledge tokens. A semantic token is a stable identifier plus a precise meaning in a supplied context, not necessarily one ID in an existing LLM tokenizer. New identifiers should express testable concepts, not simply rename familiar words or claim mathematical priority.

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
