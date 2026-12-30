# Languages and scripts in Notation Lab

The [language browser](../docs/notation.html#languages) separates three kinds of evidence.

| Question | Evidence | Coverage |
| --- | --- | --- |
| Does this language have a registered identifier? | [IANA language subtag registry](https://www.iana.org/assignments/language-subtag-registry/language-subtag-registry), 2026-12-29 | 7,861 individual language subtags and 63 macrolanguages |
| What strings appear in this locale's exemplars? | [CLDR exemplars](https://cldr.unicode.org/translation/core-data/exemplars), 49.1.0 | 656 locales across 253 subtags, 22,437 distinct strings including 576 multiscalar sequences |
| Which script does Unicode assign to this named character? | [Unicode 18.0 Script](https://www.unicode.org/Public/18.0.0/ucd/Scripts.txt) | All 172,808 named scalars across 177 values, including Common and Inherited |

The language index includes signed and historical languages. It excludes collections, special identifiers, private use and deprecated records. For the 7,671 subtags without dedicated locale records, 7,024 have a CLDR likely script and 647 have neither. Use the coverage filter to explore those gaps. Likely scripts are defaults for locale matching. A shared script cannot establish a language's alphabet, usage, segmentation or grammar. Script variants and composite codes such as Hans and Jpan link to related Unicode inventories.

CLDR includes inherited defaults. Some valid text falls outside these finite sets. Exact lookup keeps combining sequences, case, format controls and letter sequences intact. Try Hungarian `dzs` (one exemplar, three graphemes), Arabic `U+200D` (invisible joiner) or Mexican Spanish `ñ` and its decomposed spelling `n` + `U+0303`. The dotted circle used to display a mark stays out of the loaded text. Search Unicode scripts by name, scalar or U+ code even if your font lacks a glyph.

The proof boundary remains the tokenizer. Text can round-trip through the scalar representation irrespective of these data sets. Registry facts, locale conventions, rendering and translation are outside that guarantee.

## Measured tokenizer coverage

The language browser can filter any script or exemplar set by token count. The build measures all 1,112,064 Unicode scalars, checks the ranked trace against ordinary tiktoken IDs and preserves a separate count for each of the 576 multiscalar exemplars. The table below restricts those measurements to **named** scalars, each encoded on its own.

| Vocabulary | 1 ID | 2 IDs | 3 IDs | 4 IDs |
| --- | ---: | ---: | ---: | ---: |
| o200k_base | 5,220 | 31,394 | 29,373 | 106,821 |
| cl100k_base | 1,321 | 21,737 | 41,484 | 108,266 |

A glyph may need several byte fragments. An adjacent word or space may change the boundaries. The counts do not measure proficiency, accessibility, or frequency in natural text. See the [replay protocol](lexicon.md).

## Rebuild and test

Use Python 3.9+, curl and Node. The builder checks SHA-256 pins before parsing and reuses downloads in the cache. Drop `--check` to write the generated JSON and license.

```sh
python3 scripts/build_languages.py --cache /tmp/tokenlib-languages --check
node --test docs/tests/languages.cjs
```

The registry URL is mutable. The builder starts from CLDR's frozen 2026-08-08 mirror and applies an explicit name, scope and membership delta. Pass `--registry PATH` to compare with a local copy of the pinned 2026-12-29 IANA snapshot. CLDR's full locale list contributes every entry except the undetermined root `und`. Each locale references eight pooled sets in the field order in [the builder](../scripts/build_languages.py). The parser accepts the literal, escaped and braced patterns used by this release. It rejects unsupported operators. The tests replay every pooled member through the browser codec and independently enumerate the script partition from the Atlas.
