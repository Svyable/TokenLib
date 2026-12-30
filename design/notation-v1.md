# TokenLib notation v1

A certificate records a source, a mode and the exact output of one deterministic lexical convention. It lets an independent checker reject a plausible explanation of the wrong text, an incorrect split or an incorrectly labelled offset. It cannot determine what an author intended.

## Try a falsifier

Enter `\alpha` in LaTeX mode. Its ID is `1114132`. Paste `92 97 108 112 104 97` into the ID decoder. Both sequences decode to the same spelling. Only the single ID is canonical in LaTeX mode. The six IDs are canonical in plain text. A decoder alone would miss the difference.

The separate [streaming scanner](notation-codec.md) treats percent literally. [NotationBridge](../TokenLib/Semantics/NotationBridge.lean) proves that canonical streams convert back exactly through their spellings and all 55 prior script mappings agree. The checked ranked-merge adapter consumes the recovered UTF-8 bytes. The [square example](../TokenLibTest/Notation.lean) starts with scalar ID 178, splits the bytes C2 B2 and merges them into a separate vocabulary's ID 256.

## Source rules

- `text` reads one Unicode scalar per lexical token. `latex` recognizes a fixed subset across the entire input. Neither mode normalizes or drops characters.
- After a backslash, take a maximal nonempty run of ASCII letters, or one nonletter scalar. Preserve a final lone backslash. An unescaped percent consumes a comment up to, but excluding, CR or LF. Retain CR and LF separately.
- In LaTeX mode, braces, underscore, caret, dollar, ampersand, hash and tilde each get their own marker. Remaining scalars use Unicode 18 categories and compatibility tags. The [data generator](../scripts/build_notation.py) defines exact intervals. The category called `invisible` covers non-space controls and formats. Visibility and glyph choice depend on rendering.
- Depth is recorded before each token. An opening brace pushes a scope and a closing brace pops it, saturating at zero. A pending underscore or caret applies to one lexical atom or an entire following group. ASCII space, tab, CR, LF and comments leave it pending. A new marker supersedes an unfinished one. A glyph's own sub/super compatibility tag takes precedence on its row. A closing brace cancels a pending marker and restores the enclosing scope for the next token. The browser flags some malformed inputs. Valid source traces exist even for broken syntax.
- Compare `x^12` (only 1 in the superscript slot) with `x^{12}` (both digits). A command consumes one lexical slot. Arguments of macros such as `\frac` are never inferred. There is no math-mode detection, configurable category code table, verbatim environment handling, macro expansion, typesetting or algebraic equivalence test.

## ID vocabulary

The [ordered list](../TokenLib/Semantics/NotationIds.lean) is frozen for v1. Decimal IDs 1114112 through 1114418 encode 307 complete control words in lexical order, including their backslash. Only a matching `controlWord` can use one. All other tokens emit their exact scalar values in order. Surrogates and out-of-book IDs are rejected. An unknown word like `\alphax` is a single lexical token and seven IDs. No match is taken inside a longer word, escaped text or a comment.

The [vocabulary test](../docs/tests/notation.cjs) derives the list from the pinned reference, checks the order against a fixed digest and tests every ID. Changes to the book or rules require a new schema. These numbers are local to TokenLib. The Atlas uses separate pinned vocabularies for model counts.

## Certificate and replay

Each JSON object has five fields. The schema is `TokenLib.Notation.1`, `mode` is `text` or `latex`, `source` is the exact input string, `ids` is the numeric stream, and `tokens` is an ordered array of rows.

```json
{"schema":"TokenLib.Notation.1","mode":"latex","source":"x²","ids":[120,178],"tokens":[["scalar","x",0,1,0,1,0,""],["supGlyph","²",1,2,1,3,0,"sup"]]}
```

Rows contain kind, raw spelling, scalar start and end, UTF-8 start and end, depth and script (`""`, `"sub"`, `"sup"`). Ranges start at zero and exclude the end. The [trace checker](../TokenLib/Semantics/NotationTrace.lean) proves that accepted ranges are nonempty, contiguous and end at both total lengths. [verifyIds_iff](../TokenLib/Semantics/NotationIds.lean) characterizes acceptance of the complete typed record. The result holds for arbitrary finite scalar lists and any fixed command book.

```sh
lake build TokenLib
lake env lean --run checks/ReplayNotation.lean TokenLib-Notation.json original.txt
```

Omit `original.txt` to check against the embedded source only. With an original, the bytes must match exactly, including a BOM or final newline. Editing a textarea can change line endings. The browser has a 4,096 UTF-16 unit limit and rejects unpaired surrogates. The JSON parser, file IO, UCD extraction, JavaScript and browser rendering are outside the Lean theorem. Replay checks consistency of parsed data. It provides no author authentication.

## Reference and reproduction

The [Geek to Me extract](../docs/geek-notation.json) includes 24 Greek entries, 30 entries from the Latin notation registry (four cover Greek letters), 352 symbols, 686 examples, 1,217 contextual uses, 29 equations, 134 equation parts, 196 keyboard positions and ten Lean input hints. Registry membership is editorial. The same glyph can appear several times. Suggested commands may require packages. Readings and variants are never used to silently substitute one scalar for another.

[ScriptCodec](../TokenLib/Semantics/ScriptCodec.lean) uses the direct Unicode compatibility mappings. For a, o and ɜ, the higher-numbered glyph is canonical. The aliases ª, º and ᵌ and the five multi-scalar expansions ℠, ™, 🅪, 🅫 and 🅬 remain inspectable. The reversible converter rejects them. The distinction between U+2212 and ASCII hyphen-minus is preserved. The proof of `metadata_budget_iff` measures the number of possible metadata values with the baseline supplied, independently of a storage format.

Run from the repository root with Lean 4.36 and Node 22.13 or newer. The standard [Atlas build](../CONTRIBUTING.md#character-atlas) checks both generated tables against the pinned UCD. The site and routine tests do not fetch Geek to Me. For the optional reference refresh check, an adjacent clone must contain commit `ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5`.

```sh
bash checks/verify.sh
npm test
python3 scripts/mobile_site_test.py docs
node scripts/import_geek.mjs ../geek-to-me --check
```

The native suite includes [browser-to-Lean fixtures](../checks/notation-cases.cjs), lexical boundary counterexamples and negative controls for every certificate column. See the [Geek to Me MIT notice](../docs/geek-LICENSE.txt) and [Unicode License v3 and source pins](../scripts/unicode-sources.json).
