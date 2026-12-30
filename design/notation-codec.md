# Verified source notation codec

A lossless lexical layer separate from ScalarAtlas (UTF-16) and TokenBoundaries (byte-token cuts). The input is a list of valid Unicode scalars or Lean String. Every token has a nonempty raw spelling. The encoder preserves the original scalar stream, gives one canonical token stream, and returns an auditable source prefix at each token offset. Scalar offsets increase by exactly the spelling length; the final UTF-8 byte offset equals the source byte length. These offsets are not UTF-16 or grapheme boundaries.

The grammar is intentionally fixed:
- backslash + maximal run of ASCII letters is a control word;
- backslash + one non-letter scalar is a control symbol;
- terminal backslash is a dangling-escape token;
- braces and `_`/`^` are tagged markers unless consumed by a control symbol;
- selected encoded superscript/subscript glyphs retain raw glyph and annotate a compatibility base and side;
- all other scalars are literal, including whitespace, combining marks, emoji joiners and private-use positions.

The 55 selected scalar annotations use mathematical digits, signs, parentheses and available common letters. See [Unicode 18 superscript/subscript block](https://www.unicode.org/Public/18.0.0/charts/PDF/U2070.pdf), and [Unicode character and combining-mark FAQ](https://www.unicode.org/faq/char_combmark.html). These are not arbitrary styled characters, and this is not a complete UCD classification or a Unicode normalization procedure.

The exact 10 bounded Geek to Me [Notation Lab](https://github.com/Svyable/geek-to-me/blob/ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5/src/lib/notationLab.ts) display/input pairs are advisory metadata only: e.g. literal α and `\\alpha` retain different tokens, and literal ℕ and `\\mathbb{N}` do not share a source identity. The test suite checks the actual equation-anatomy fragment `\\mathfrak u_{514}` from [this registry pin](https://github.com/Svyable/geek-to-me/blob/ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5/src/data/equationAnatomy.json).

No semantic interpretation, TeX macro expansion, variable binding, catcode changes, brace balancing, math-mode detection, grapheme segmentation, or model vocabulary is claimed. The same lexer operates on every scalar list, even broken surface syntax.

Integration plan: optionally add this as a separate Character Atlas **notation source layer**, displaying tag, raw spelling, scalar start/end and UTF-8 start/end alongside (not replacing) Unicode scalar/byte/grapheme/LLM token rows. Keep advisory hint chips separate from identity and show unknown hints. Compare a future browser implementation against Lean fixtures before claiming parity. Existing Atlas and live maps remain unchanged.
