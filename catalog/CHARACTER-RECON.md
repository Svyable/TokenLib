# Character frontier reconnaissance (2026-12-28)

Do not rebuild Unicode from scratch. These are public observed revisions and hosted workflow snapshots, not local independent replay or a license to copy donor code. The proposed downstream problem is Unicode-aware and language-fair token budgeting with exact evidence.

| Source | Pin | Scope | Toolchain | Hosted runs |
|---|---|---|---|---|
| [fgdorais/lean4-unicode-basic](https://github.com/fgdorais/lean4-unicode-basic/tree/9e0e709937564e906ad37d2f4214b04b2a662484) | `9e0e7099` | character property tables | leanprover/lean4:v4.38.0-rc2 | [Push to Nightly: success](https://github.com/fgdorais/lean4-unicode-basic/actions/runs/50650954515); [Build: success](https://github.com/fgdorais/lean4-unicode-basic/actions/runs/50650954610) |
| [fgdorais/lean4-unicode-data](https://github.com/fgdorais/lean4-unicode-data/tree/fd51ead245654d2ae9a0fa2f31ca4bc281ffedb3) | `fd51ead2` | UCD access | leanprover/lean4:v4.38.0-rc2 | [CD Pipeline: success](https://github.com/fgdorais/lean4-unicode-data/actions/runs/50612616779) |
| [fgdorais/lean4-unicode-format](https://github.com/fgdorais/lean4-unicode-format/tree/deb800ec17d359e4df6547956284ad82cf707d5b) | `deb800ec` | UTF-8/16/32 strict/lossy encoding | leanprover/lean4:v4.38.0-rc2 | [CD Pipeline: success](https://github.com/fgdorais/lean4-unicode-format/actions/runs/51780235714) |
| [fgdorais/lean4-unicode-lemmas](https://github.com/fgdorais/lean4-unicode-lemmas/tree/135e9bf9421dce684c18af94198fb87fe0ca399a) | `135e9bf9` | character property lemmas | leanprover/lean4:v4.38.0-rc2 | [CD Pipeline: success](https://github.com/fgdorais/lean4-unicode-lemmas/actions/runs/50509510908) |
| [fgdorais/lean4-unicode-extra](https://github.com/fgdorais/lean4-unicode-extra/tree/491b514fa667558c84d92ca7544e855490eec724) | `491b514f` | normalization and segmentation algorithms | leanprover/lean4:v4.38.0-rc2 | [CD Pipeline: success](https://github.com/fgdorais/lean4-unicode-extra/actions/runs/51921664444) |
| [autnmy/lean-unicode-graphemes](https://github.com/autnmy/lean-unicode-graphemes/tree/9b8f281f51211fc7c89d261ee76940a74a09890e) | `9b8f281f` | UAX #29 grapheme reference and fast segmenter | leanprover/lean4:v4.35.0 | [Benchmark: success](https://github.com/autnmy/lean-unicode-graphemes/actions/runs/43881246443); [CI: success](https://github.com/autnmy/lean-unicode-graphemes/actions/runs/43881246372) |
| [jpyxal-straylight/unicode-lean](https://github.com/jpyxal-straylight/unicode-lean/tree/be0928ba9d65102061e12aaf3612ca2c40a4900d) | `be0928ba` | UCD 17 conformance and algorithms | leanprover/lean4:v4.28.0 | [ci: success](https://github.com/jpyxal-straylight/unicode-lean/actions/runs/26368073614) |
| [aiartlord/unicode-lean](https://github.com/aiartlord/unicode-lean/tree/a874cf2b4129aab17e8aef2c0c6a8811714b3b5e) | `a874cf2b` | expanded UCD 17 algorithms and security detectors | leanprover/lean4:v4.35.0 | [reproducibility: success](https://github.com/aiartlord/unicode-lean/actions/runs/44170824054); [ci: failure](https://github.com/aiartlord/unicode-lean/actions/runs/44170823953) |
| [goffrie/lean-utf8-ordering](https://github.com/goffrie/lean-utf8-ordering/tree/63f10fc778f50d586e9d5020a41c09452c7e90f1) | `63f10fc7` | UTF-8 ordering development | leanprover/lean4:v4.30.0-rc2 | [Lean Action CI: success](https://github.com/goffrie/lean-utf8-ordering/actions/runs/25583826601) |

The Dorais family and grapheme project have Apache-2.0 notices; preserve these and Unicode source-data terms. The ordering project license was not verified; source ideas only, do not copy. The projects using Lean 4.28, 4.35 and 4.38.0-rc2 cannot be assumed compatible. The `autnmy` README reports exact join, nonempty, rule agreement, boundary agreement and a fast/reference equivalence proof. The `jpyxal-straylight` README distinguishes general lemmas from finite conformance datasets; the aiartlord fork has mixed CI. Independent replay is not claimed here.

Primary standards: [UCD 18.0 counts](https://www.unicode.org/versions/stats/charcountv18_0.html), [UAX 44](https://unicode.org/reports/tr44/), [UAX 29](https://unicode.org/reports/tr29/). The Unicode standard provides repertoire and segmentation, not a universal guarantee of font coverage or a per-language model vocabulary. [Indian-language tokenizer study](https://arxiv.org/abs/2607.24276) reports disparate costs on pinned benchmark sources; replicate against actual token artifacts rather than assume every tokenizer is unfair. [Geek to Me](https://github.com/Svyable/geek-to-me) is an existing math notation and formal-evidence atlas; link, do not relicense its assets.

## Small reproducible control

Measured locally with Node 24, ICU 78.3, Unicode 17.0, `Intl.Segmenter('und',{granularity:'grapheme'})`. This is a browser/runtime experiment, not Unicode 18 conformance or Lean verification.

| text | UTF-8 bytes | code points | graphemes |
|---|---:|---:|---:|
| e + U+0301 | 3 | 2 | 1 |
| क्षि | 12 | 4 | 1 |
| ക്ഷി | 12 | 4 | 1 |
| ক্ষি | 12 | 4 | 1 |
| கி | 6 | 2 | 1 |
| 👩‍🔬 | 11 | 3 | 1 |

Python 3.12.16, Unicode 15.0, `str.isidentifier` accepted नमस्ते, தமிழ் and বাংলা, rejected 👩‍🔬 and x≤y; NFKC maps K and K to K. Version labels matter. We did not run a pinned tokenizer on this text because the executor lacked the tokenizer package. Never substitute byte counts for token counts or infer script-level disparities from this small example.

## Highest-value downstream bridge

Use exact source-matched grapheme boundary lists as the permitted cuts for text truncation. Let `C(k)` be the exact number of model tokens for the prefix at boundary k (tokenizer identity, version, special-token policy pinned). There is a longest affordable boundary if the empty prefix is affordable. Check all permitted prefixes or a justified optimization; token counts need not be monotone under string extension because merge rules can change the encoding of earlier bytes. A synthetic cost decreasing from 2 to 1 as a two-character prefix is extended is enough to falsify a first-over-budget stopping argument. Prove attainment, feasibility, maximal length and no split within a specified grapheme; connect to actual donor segmentation on a compatible Lean version and separately compare real language samples under the pinned tokenizer. Do not claim tokenization fairness merely from grapheme-safe truncation.

The public-good direction is to combine Unicode coverage, language-specific keyboard/font access and equal-text-content tokenizer benchmarks in a downstream decision instrument, without pretending one script equals one language. Study comparable parallel-text datasets and their licenses; publish assumptions, corpus, median and tails, caveats and exact code.
