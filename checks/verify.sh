#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"
mapfile -t sources < <(find TokenLib TokenLibTest -type f -name '*.lean' | LC_ALL=C sort)
audits=(checks/*Audit.lean)
if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*axiom[[:space:]]' \
    "${sources[@]}" TokenLib.lean TokenLibTest.lean "${audits[@]}" checks/ReplayNotation.lean checks/ReplayLexicon.lean checks/ReplayPortable.lean; then exit 1; fi
if [[ ! -f node_modules/tiktoken/package.json ]]; then
  npm ci --ignore-scripts --no-audit --no-fund
fi
node --test scripts/catalog.test.mjs docs/tests/notation.cjs docs/tests/portable.cjs
node --check docs/workshop.js
lake build TokenLib TokenLibTest
cases="$(mktemp)"
trap 'rm -f "$cases"' EXIT
node checks/notation-cases.cjs "$cases"
lake env lean -DwarningAsError=true --run checks/ReplayNotation.lean --test-batch "$cases"
node checks/portable-cases.cjs "$cases"
lake env lean -DwarningAsError=true --run checks/ReplayPortable.lean --test-batch "$cases"
rm -f "$cases"
trap - EXIT
node checks/replay-lexicon.cjs --test
for file in "${sources[@]}" TokenLib.lean TokenLibTest.lean; do
  lake env lean -DwarningAsError=true "$file"
done
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
for audit in "${audits[@]}"; do
  lake env lean -DwarningAsError=true "$audit" | tee -a "$out"
done
python3 - "$out" "${audits[@]}" <<'PY'
import pathlib, re, sys
text=pathlib.Path(sys.argv[1]).read_text()
pins=[line.split()[-1] for name in sys.argv[2:] for line in pathlib.Path(name).read_text().splitlines() if line.startswith("#print axioms ")]
expected=len(pins)
assert expected > 0 and len(set(pins)) == expected, "Empty or duplicate audit pins"
groups=re.findall(r"depends on axioms: \[([^\]]*)\]",text)
assert len(groups)+text.count("does not depend on any axioms")==expected, text
for group in groups:
    assert set(x.strip() for x in group.split(",")) <= {"propext","Classical.choice","Quot.sound"}, group
print(f"Standard-only named audits: {expected}")
PY
lake env leanchecker --fresh --verbose TokenLib.Semantics.Portable
for file in "${sources[@]}"; do
  module="${file%.lean}"
  lake env leanchecker --verbose "${module//\//.}"
done
echo "Independent module replays: ${#sources[@]}"
