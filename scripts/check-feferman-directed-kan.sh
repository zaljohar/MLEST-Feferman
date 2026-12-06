#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c feferman-directed-kan.sha256
command -v lake >/dev/null || { echo 'BLOCKED: pinned Lean/Lake missing'; exit 2; }
mkdir -p verification-feferman-directed-kan
lake env lean --version | tee verification-feferman-directed-kan/toolchain.log
lake build MLEST.Feferman.Operational.TailKanEndpoint 2>&1 | tee verification-feferman-directed-kan/build.log
lake env lean --trust=0 AuditFefermanDirectedKan.lean 2>&1 | tee verification-feferman-directed-kan/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
p=Path('verification-feferman-directed-kan')
allowed={'propext','Classical.choice','Quot.sound'}
expected=re.findall(r'^#print axioms (\S+)$',Path('AuditFefermanDirectedKan.lean').read_text(),re.M)
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",(p/'axioms.log').read_text(),re.M)
assert [n for n,_ in reports]==expected,'Missing or unexpected axiom reports'
for name,axs in reports:
    assert not ({a.strip() for a in axs.split(',') if a.strip()}-allowed),name
assert not re.search(r'\bsorryAx\b|declaration uses .sorry.|\berror:',(p/'build.log').read_text()+(p/'axioms.log').read_text())
print('Listed directed Kan proof endpoints passed build and axiom inventory checks.')
PY
