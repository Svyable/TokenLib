#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Build the same-origin Unicode lookup bundle from pinned release files.

Run python3 scripts/build_unicode.py before serving docs/. To reuse previously
verified downloads supply --cache DIR. Existing cache entries are always hashed.
The license snapshot is bundled with the pins since the current license URL
is independent of the versioned release directory.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess

if __package__:
    from . import build_notation
else:
    import build_notation

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "unicode-sources.json").read_text(encoding="utf-8"))
OUTPUT = HERE.parent / "docs/data/unicode.json"
LIMIT = 0x110000


def checked_bytes(label, data, digest):
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {label}")
    return data


def read_file(relative, cache):
    url = PINS["base"] + relative
    path = cache / Path(relative).name if cache else None
    if path and path.exists():
        raw = path.read_bytes()
    else:
        raw = subprocess.check_output([
            "curl", "-fsSL", "--proto", "=https", "--connect-timeout", "10",
            "--max-time", "45", "--retry", "2", url,
        ])
    checked_bytes(relative, raw, PINS["sha256"][relative])
    if path and not path.exists():
        path.write_bytes(raw)
    return Path(relative).name, raw.decode("utf-8")


def rows(text):
    for line in text.splitlines():
        record = line.partition("#")[0].strip()
        if record:
            yield [v.strip() for v in record.split(";")]


def ranges(text, property_name=None):
    spans = []
    for fields in rows(text):
        if property_name is not None and fields[1] != property_name:
            continue
        interval, value = fields[0], fields[-1]
        parts = interval.split("..")
        spans.append([int(parts[0], 16), int(parts[-1], 16), value])
    result = []
    for start, end, value in sorted(spans):
        if not 0 <= start <= end < LIMIT or (result and start <= result[-1][1]):
            raise ValueError(f"Invalid or overlapping range at {start:X}")
        if result and start == result[-1][1] + 1 and value == result[-1][2]:
            result[-1][1] = end
        else:
            result.append([start, end, value])
    return result


def pack_names(text):
    # DerivedName already includes the algorithmic Hangul syllable names.
    # Keep the other algorithmic names as literal UCD patterns, including
    # singleton patterns such as the Khitan character at U+18CFF.
    runs = []
    for start, end, name in ranges(text):
        if "*" in name:
            runs.append([start, end, name])
        elif start != end:
            raise ValueError(f"Expected name pattern at {start:X}")
        elif runs and runs[-1][1] + 1 == start and isinstance(runs[-1][2], list):
            runs[-1][1] = end
            runs[-1][2].append(name)
        else:
            runs.append([start, end, [name]])
    return runs


def parse_emoji(text):
    # UTS #51 RGI includes both components and fully-qualified sequences.
    # Preserve CLDR presentation order and keep ZWJ and variation selectors.
    group = None
    entries = []
    for line in text.splitlines():
        if line.startswith("# group: "):
            group = line.split(": ", 1)[1]
        record, _, comment = line.partition("#")
        if not record.strip():
            continue
        codes, status = map(str.strip, record.split(";"))
        if status not in ("fully-qualified", "component"):
            continue
        glyph = "".join(chr(int(cp, 16)) for cp in codes.split())
        example, _, name = comment.split(maxsplit=2)
        if not group or glyph != example:
            raise ValueError(f"Invalid emoji record at {codes}")
        entries.append([glyph, name, group])
    return entries


def grapheme_tests(text):
    """Read every marked break independently of the browser segmenter."""
    vectors = []
    for (line,) in rows(text):
        if not (line.startswith("÷") and line.endswith("÷")):
            raise ValueError(f"Missing outer boundaries in {line}")
        vectors.append([
            "".join(chr(int(cp.strip(), 16)) for cp in cluster.split("×"))
            for cluster in line[1:-1].split("÷")
        ])
    return {"version": PINS["version"], "license": PINS["license"], "vectors": vectors}


def bundle(files):
    categories = ranges(files["DerivedGeneralCategory.txt"])
    scripts = ranges(files["Scripts.txt"])
    blocks = ranges(files["Blocks.txt"])
    names = pack_names(files["DerivedName.txt"])
    aliases = {}
    for code, name, _ in rows(files["NameAliases.txt"]):
        aliases.setdefault(int(code, 16), []).append(name)
    emoji = parse_emoji(files["emoji-test.txt"])
    counts = Counter()
    for start, end, category in categories:
        counts[category] += end - start + 1
    named = sum(end - start + 1 for start, end, _ in names)
    unnamed = sum(counts[key] for key in ("Cc", "Cn", "Cs", "Co"))
    if sum(counts.values()) != LIMIT or named + unnamed != LIMIT:
        raise ValueError("Incomplete category or name coverage")
    # Noncharacters are 32 reserved positions plus the last two of each plane.
    noncharacters = 32 + 2 * 17
    stats = {
        "codePoints": LIMIT, "scalars": LIMIT - counts["Cs"], "named": named,
        "controls": counts["Cc"], "privateUse": counts["Co"], "surrogates": counts["Cs"],
        "noncharacters": noncharacters, "unassigned": counts["Cn"] - noncharacters,
        "blocks": len(blocks), "scripts": len({s for _, _, s in scripts}),
        "aliases": sum(map(len, aliases.values())), "emoji": len(emoji),
        "zwj": sum("\u200d" in glyph for glyph, _, _ in emoji),
    }
    return {
        "schema": 1, **PINS, "stats": stats, "categories": categories,
        "scripts": scripts, "blocks": blocks, "names": names,
        "aliases": aliases, "emoji": emoji,
        "graphemes": ranges(files["GraphemeBreakProperty.txt"]),
        "conjuncts": ranges(files["DerivedCoreProperties.txt"], "InCB"),
        "pictographs": [r[:2] for r in ranges(files["emoji-data.txt"], "Extended_Pictographic")],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="optional raw file cache directory")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    checked_bytes("license", PINS["license"].encode("utf-8"), PINS["licenseSha256"])
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as workers:
        files = dict(workers.map(lambda path: read_file(path, args.cache), PINS["sha256"]))
    build_notation.generate(files["UnicodeData.txt"], check=True)
    data = bundle(files)
    tests = grapheme_tests(files["GraphemeBreakTest.txt"])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for target, obj in [(args.output, data), (args.output.with_name("grapheme-tests.json"), tests)]:
        target.write_text(json.dumps(obj, ensure_ascii=False, separators=(",", ":")),
                          encoding="utf-8")
    print(f"Built Unicode {data['version']} ({args.output.stat().st_size:,} bytes)")
    print(f"Extracted {len(tests['vectors'])} default grapheme test vectors")
    print(data["stats"])


if __name__ == "__main__":
    main()
