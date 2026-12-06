#!/usr/bin/env bash
# Fresh checkpoint checks. This script is not a certification of the five
# locks or the seven semantic audits; those require independent evidence.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c feferman-naturality.sha256
command -v lean >/dev/null && command -v lake >/dev/null || { echo 'BLOCKED: pinned Lean/Lake missing'; exit 2; }
logs=verification-feferman-naturality
mkdir -p "$logs"
lake env lean --version | tee "$logs/toolchain.log"
grep -q 'version 4.36.0' "$logs/toolchain.log" || { echo 'Wrong toolchain'; exit 2; }
lake build MLEST.Feferman.Operational.NaturalityCheckpoint 2>&1 | tee "$logs/build.log"
lake env lean --trust=0 AuditFefermanNaturality.lean 2>&1 | tee "$logs/axioms.log"
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-feferman-naturality')
allowed={'propext','Classical.choice','Quot.sound'}
expected=re.findall(r'^#print axioms (\S+)$',Path('AuditFefermanNaturality.lean').read_text(),re.M)
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",(p/'axioms.log').read_text(),re.M)
assert [n for n,_ in reports]==expected,'Missing or unexpected axiom reports'
for name,axs in reports:
    assert not ({a.strip() for a in axs.split(',') if a.strip()}-allowed),name
assert not re.search(r'\bsorryAx\b|declaration uses .sorry.|\berror:',(p/'build.log').read_text()+(p/'axioms.log').read_text())
print('Listed checkpoint endpoints passed build and axiom inventory checks.')
PY
