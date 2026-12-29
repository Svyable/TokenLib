#!/usr/bin/env bash
# SPDX-License-Identifier: 0BSD
set -euo pipefail
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$HERE"
if grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*axiom[[:space:]]' TokenLib/Semantics/SetPositionalSeam.lean TokenLib/Semantics/InteractionAudit.lean TokenLibTest/SetPositionalSeam.lean; then exit 1; fi
node --test scripts/catalog.test.mjs
lake build TokenLib TokenLibTest
for file in TokenLib/Semantics/Trilock.lean TokenLibTest/Trilock.lean TokenLib/Semantics/OrderInvariant.lean TokenLibTest/OrderInvariant.lean TokenLib/Semantics/SetPositionalSeam.lean TokenLib/Semantics/InteractionAudit.lean TokenLibTest/SetPositionalSeam.lean TokenLib.lean TokenLibTest.lean; do
  lake env lean -DwarningAsError=true "$file"
done
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
lake env lean -DwarningAsError=true checks/TrilockAudit.lean | tee "$out"
lake env lean -DwarningAsError=true checks/OrderInvariantAudit.lean | tee -a "$out"
lake env lean -DwarningAsError=true checks/InteractionAudit.lean | tee -a "$out"
python3 - "$out" <<'PY'
import pathlib, re, sys
text=pathlib.Path(sys.argv[1]).read_text()
expected=sum(line.startswith("#print axioms ") for name in ("checks/TrilockAudit.lean", "checks/OrderInvariantAudit.lean", "checks/InteractionAudit.lean") for line in pathlib.Path(name).read_text().splitlines())
groups=re.findall(r"depends on axioms: \[([^\]]*)\]",text)
assert len(groups)+text.count("does not depend on any axioms")==expected, text
for group in groups:
    assert set(x.strip() for x in group.split(",")) <= {"propext","Classical.choice","Quot.sound"}, group
print(f"Standard-only named audits: {expected}")
PY
lake env leanchecker --verbose TokenLib.Semantics.Trilock
lake env leanchecker --verbose TokenLibTest.Trilock
lake env leanchecker --verbose TokenLib.Semantics.OrderInvariant
lake env leanchecker --verbose TokenLibTest.OrderInvariant
lake env leanchecker --verbose TokenLib.Semantics.SetPositionalSeam
lake env leanchecker --verbose TokenLib.Semantics.InteractionAudit
lake env leanchecker --verbose TokenLibTest.SetPositionalSeam
