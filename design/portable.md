# Symbol Workshop

A creator can send `π₂`, an emoji, or an entire line of mixed scripts through a channel that accepts only printable ASCII. In the [workshop](../docs/workshop.html), choose **Open UTF-8** for byte-sensitive work, select a grapheme to inspect its scalars and try **Decode**. Compare the ordinary token IDs for the two spellings before choosing which to use.

## Two types of message

The `text` mode carries a list of Unicode scalars in logical order. Every ASCII character from space to tilde passes through unchanged except the backslash, which doubles. Other scalars use `\u{HEX}` with the shortest uppercase hexadecimal numeral. A successful read requires canonical spelling. For instance, `\u{41}`, `\u{03C0}`, `\u{3c0}` and `\u{D800}` all fail.

| Input in text mode | Printable payload |
| --- | --- |
| `π₂` | `\u{3C0}\u{2082}` |
| Seven literal characters `\u{3C0}` | `\\u{3C0}` |
| `é` as U+00E9 | `\u{E9}` |
| `e` followed by U+0301 | `e\u{301}` |
| `👩🏽‍🔬` | `\u{1F469}\u{1F3FD}\u{200D}\u{1F52C}` |
| NUL followed by CRLF | `\u{0}\u{D}\u{A}` |

The `tagged` mode carries literal scalars and user-defined slots. Slots 0 through 137467 use the private-use ranges U+E000–F8FF, U+F0000–FFFFD and U+100000–10FFFD in order. The inner Unicode stream gives a slot its bare private-use character. A literal private character or backslash gets a leading backslash. The outer layer applies the same printable encoding as text mode.

| Input | Mode | Printable payload |
| --- | --- | --- |
| Slot 82 | `tagged` | `\u{E052}` |
| Literal U+E052 | `tagged` | `\\\u{E052}` |
| Literal U+E052 | `text` | `\u{E052}` |

**Send the mode with the payload.** The first and last rows are identical on the wire. A symbol's role survives inside tagged mode. Its definition and font still need a shared agreement. You can concatenate complete payloads of the same mode. Keep boundaries separately if you need to recover where one message ends. Adjacent literal runs become a single run.

## What Lean proves

- [AsciiSpelling](../TokenLib/Semantics/AsciiSpelling.lean) proves that output is printable, every scalar has an unambiguous spelling even with a following suffix, and decoding succeeds exactly for the canonical encoding. The arguments cover arbitrary finite lists.
- [GlyphWire](../TokenLib/Semantics/GlyphWire.lean) proves exact recovery of the sequence of tagged atoms, including private literals interleaved with custom symbols.
- Both layers have an `escape_necessary` theorem and a matching `literal_singleton_iff`. In text mode an injective, empty-preserving encoder respecting concatenation must change at least one printable ASCII literal to encode all Unicode in printable ASCII. Otherwise it fixes every possible output, including its own spelling of π. At the inner layer, if slots keep their bare private characters, at least one non-private literal must change by the same argument. Backslash alone attains each bound. These are counts of exceptional literals. They do not minimize the total message length.
- [Portable](../TokenLib/Semantics/Portable.lean) composes both layers, proves the role distinction and mode collision, and proves recovery through TokenLib's own notation IDs for both lexer modes and any supplied vocabulary. Actual `o200k_base` and `cl100k_base` IDs are computed separately by the pinned browser tokenizer.

## Reproduce a certificate

A workshop download contains four fields. Each atom is `[0, scalar]` or `[1, slot]` using decimal numbers. Only tagged mode admits slots. For example, the following contains π and slot 82. JSON escapes each payload backslash once more.

```json
{"format":"TokenLib.Portable.1","mode":"tagged","atoms":[[0,960],[1,82]],"ascii":"\\u{3C0}\\u{E052}"}
```

From the repository root, run the command matching your download.

```sh
lake build TokenLib
lake env lean --run checks/ReplayPortable.lean TokenLib-tagged.json
lake env lean --run checks/ReplayPortable.lean TokenLib-text.json original.txt
```

The optional original file is compared byte for byte in text mode. Without it the [checker](../checks/ReplayPortable.lean) verifies the internal agreement of atoms, mode and payload. An internally consistent replacement passes, so keep the original for provenance. A raw UTF-8 file cannot witness private symbol roles. JSON parsing, file I/O and the JavaScript implementation are outside the Lean proofs.

The editor accepts up to 4,096 UTF-16 code units. The tagged editor and certificate checker accept 4,096 atoms. The checker bounds the decoded ASCII field at 49,152 bytes. A UTF-8 file import retains its initial BOM, NUL and CRLF. Text areas display CR and CRLF as LF. Clipboard software may transform text before it arrives. The format applies no Unicode normalization.

## Data and tests

The character tray uses the [Atlas tables](../docs/atlas.html#sources), the [notation mappings](notation-v1.md) and the [language index](languages.md). The pinned set has 172,808 named scalars, 3,972 emoji entries including components, and exemplar inventories for 656 locales. A locale inventory can be incomplete or contain multiscalar entries. Any scalar can be entered by code point, including one with no glyph in your font. Encoding coverage alone says nothing about translation, spelling rules or model fluency.

```sh
npm ci --ignore-scripts
npm run build
npm test
bash checks/verify.sh
python3 scripts/mobile_site_test.py docs
```

The last command needs Playwright and Chromium. The Node tests exercise every scalar and private slot, the emoji table and every distinct locale exemplar. The Lean run includes positive and altered browser certificates, named axiom checks and fresh kernel replay. The browser test exercises file import, downloads, search, character insertion and role recovery on narrow and desktop screens.
