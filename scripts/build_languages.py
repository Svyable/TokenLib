#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Pin the locale and script indexes. A refresh requires explicit pin changes.

Run python3 scripts/build_languages.py --cache DIR [--check].
Optionally compare the frozen IANA delta with --registry PATH_TO_DEC_29_FILE.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
VERSION = "49.1.0"
IANA = "https://www.iana.org/assignments/language-subtag-registry/language-subtag-registry"
PINS = {
    "cldr-misc-full.tgz": "222b4d525fa19578ba2af17f4a86e653134b5d66865640c32e49ffa0588dac45",
    "cldr-core.tgz": "d8448a6546c57fc542cd46e67fc29c4b6cd6864395d58b4b353d9f72f22415bc",
    "cldr-localenames-full.tgz": "a85e5b37181880b8e980dcc8544d6279fb3b80eac36d49ae37e5fd310e80e63d",
    "PropertyValueAliases.txt": "06c4c8eaf7b0bf34abe73b113da1215bd784ac254d4c223600b90267caa4bbbd",
    "registry.txt": "be21e91b6851f750a7b1a687f11209d46ad5a8471d6b10a1efc8d1dac4c8a926",
}
URLS = {
    "PropertyValueAliases.txt": "https://www.unicode.org/Public/18.0.0/ucd/PropertyValueAliases.txt",
    "registry.txt": ("https://raw.githubusercontent.com/unicode-org/cldr/release-49-1/"
                     "tools/cldr-code/src/main/resources/org/unicode/cldr/util/data/language-subtag-registry"),
}
FIELDS = ["exemplarCharacters", "auxiliary", "index", "numbers", "numbers-auxiliary",
          "punctuation", "punctuation-auxiliary", "punctuation-person"]


def fetch(name, cache):
    path = cache / name
    pkg = name.removesuffix(".tgz")
    url = URLS.get(name, f"https://registry.npmjs.org/{pkg}/-/{pkg}-{VERSION}.tgz")
    data = path.read_bytes() if path.exists() else subprocess.check_output(
        ["curl", "-fsSL", "--proto", "=https", "--retry", "3", "--max-time", "90", url])
    if sha256(data).hexdigest() != PINS[name]:
        raise ValueError(f"Source digest mismatch for {name}")
    if not path.exists():
        path.write_bytes(data)
    return data


def parse_set(pattern):
    # These published JSON sets contain literal scalars, escaped punctuation,
    # \uXXXX and braced strings only. Reject any future range or set algebra.
    if not (pattern.startswith("[") and pattern.endswith("]")):
        raise ValueError(pattern)
    result, group = [], None
    remaining = iter(pattern[1:-1])
    for c in remaining:
        if c == " ":
            continue
        if c == "\\":
            c = next(remaining)
            if c == "u":
                c = chr(int("".join(next(remaining) for _ in range(4)), 16))
            elif c not in r"-:\&[]{}^":
                raise ValueError("Unknown escape")
        elif c == "{" and group is None:
            group = []
            continue
        elif c == "}" and group:
            result.append("".join(group))
            group = None
            continue
        elif c in "{}[]-&$^:":
            raise ValueError(f"Unexpected UnicodeSet operator in {pattern}")
        (group if group is not None else result).append(c)
    if group is not None or any(not x or " " in x for x in result):
        raise ValueError("Invalid exemplar")
    return " ".join(dict.fromkeys(result))


def registry(raw):
    records = {}
    for record in raw.decode().replace("\n  ", " ").split("%%"):
        if "\nType: language\n" not in record or "\nDeprecated:" in record:
            continue
        macro = "\nScope: macrolanguage" in record
        if "\nScope:" in record and not macro:
            continue
        tag = re.search(r"\nSubtag: (.+)", record)[1]
        records[tag] = ["|".join(re.findall(r"\nDescription: (.+)", record)), macro]
    return records


def current_registry(archive, path):
    data = registry(archive)
    # IANA publishes a mutable URL. Keep the factual name/index delta from
    # the 2026-08-08 CLDR mirror so this build survives future IANA changes.
    del data["asw"]
    updates = {
        "iu": "Canadian Inuktut|Inuktitut", "abg": "Wagama|Abaga", "ate": "Mand|Atemble",
        "cuk": "San Blas Kuna|San Blas Guna", "dge": "Degenang|Degenan", "fjs": "Fiji Sign Language",
        "koz": "Amako|Korak", "lnm": "Pondi|Langam", "mgt": "Mwakai|Mongol (Papua New Guinea)",
        "nan": "Min Nan Chinese|Taigi|Taiwanese", "ppe": "Baiyamo|Papi", "ppk": "Uma (Indonesia)",
        "ppl": "Central American Nawat|Nicarao|Pipil", "roe": "Uma (Papua New Guinea)|Ronji",
        "seo": "Asaba|Suarmin", "ssj": "Wia|Sausi", "ulw": "Ulwa (Nicaragua)",
        "urg": "Kobuka|Urigina", "xiw": "Shiwa", "yev": "Yeri|Yapunda", "ygm": "Tanda|Yagomi",
        "yla": "Ulwa (Papua New Guinea)|Yaul", "yle": "Yeli Dnye|Rossel|Yele|Yeletnye",
    }
    for k, names in updates.items():
        data[k] = [names, k == "iu"]
    if path:
        raw = path.read_bytes()
        if (sha256(raw).hexdigest() != "725edc4c3278c978f4c7085df22c765f9afa5d6a251c47cfb919fa2e15bb90c8"
                or registry(raw) != data):
            raise ValueError("Expected the IANA registry of 2026-12-29 and exact delta")
    return data


def build(sources, path):
    records = current_registry(sources["registry.txt"], path)
    scripts = {}
    for line in sources["PropertyValueAliases.txt"].decode().splitlines():
        if line.startswith("sc "):
            _, short, name, *_ = (s.strip() for s in line.split("#")[0].split(";"))
            if short not in {"Zzzz", "Hrkt"}:  # No named scalar has either value.
                scripts[short] = name
    with tarfile.open(fileobj=BytesIO(sources["cldr-core.tgz"])) as f:
        full = json.load(f.extractfile("package/availableLocales.json"))["availableLocales"]["full"]
        likely = json.load(f.extractfile("package/supplemental/likelySubtags.json"))["supplemental"]["likelySubtags"]
    labels = {}
    with tarfile.open(fileobj=BytesIO(sources["cldr-localenames-full.tgz"])) as f:
        for key in ("languages", "scripts", "territories"):
            src = f.extractfile(f"package/main/en/{key}.json")
            labels[key] = json.load(src)["main"]["en"]["localeDisplayNames"][key]

    index, locales, pool = [], [], {}
    for k, (names, macro) in sorted(records.items()):
        name = labels["languages"].get(k)
        if name and name not in names.split("|"):
            names = name + "|" + names
        index.append([k, names, likely[k].split("-")[1] if k in likely else ""] + ([1] if macro else []))
    with tarfile.open(fileobj=BytesIO(sources["cldr-misc-full.tgz"])) as f:
        license_text = f.extractfile("package/LICENSE").read().decode()
        for tag in sorted(full):
            raw = f.extractfile(f"package/main/{tag}/characters.json")
            values = json.load(raw)["main"][tag]["characters"]
            if tag == "und":
                continue
            k, *parts = tag.split("-")
            if k not in records:
                raise ValueError(f"Unrecognized language {k}")
            extra = [labels["scripts"].get(x, labels["territories"].get(x, x)) for x in parts]
            ids = [pool.setdefault(parse_set(values.get(key, "[]")), len(pool)) for key in FIELDS]
            locales.append([tag, ", ".join(extra), *ids])
    if (len(index), len(locales)) != (7924, 656):
        raise ValueError("Unexpected source coverage")
    obj = dict(cldr=VERSION, unicode="18.0.0", iana="2026-12-29",
               languages=index, scripts=scripts, locales=locales, sets=list(pool))
    text = json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
    # Keep directional marks and other format controls visible in code review.
    text = re.sub("[\u061c\u200b-\u200f\u202a-\u202e\u2066-\u2069]", lambda m: f"\\u{ord(m[0]):04x}", text)
    credits = (f"Language subtag descriptions and scopes from the IANA Language Subtag Registry, 2026-12-29.\n"
               f"{IANA}\nhttps://www.iana.org/help/licensing-terms\n\n"
               f"Locale exemplars, display names and likely scripts from Unicode CLDR {VERSION}.\n"
               f"Unicode 18.0 script aliases from PropertyValueAliases.txt, see scripts/build_languages.py.\n\n")
    return {"language-data.json": text + "\n", "languages-LICENSE.txt": credits + license_text}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--registry", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=5) as workers:
        contents = dict(zip(PINS, workers.map(lambda key: fetch(key, args.cache), PINS)))
    for name, result in build(contents, args.registry).items():
        dest = ROOT / "docs" / name
        if args.check:
            if dest.read_bytes() != result.encode():
                raise ValueError("Stale " + name)
        else:
            dest.write_bytes(result.encode())
        print(name, len(result.encode()), "bytes")
