#!/usr/bin/env bash
# Additive replay. Does not edit any previously reviewed manifest or evidence.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
out=${1:-verification-feferman-diagram-bridge}
mkdir -p "$out"
sha256sum -c feferman-reviewed-source.sha256 | tee "$out/reviewed-integrity.log"
sha256sum -c feferman-diagram-bridge.sha256 | tee "$out/new-integrity.log"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  echo 'BLOCKED: pinned Lean/Lake unavailable; no new kernel verification' | tee "$out/build.log"
  exit 2
fi
lake env lean --version | tee "$out/lean-version.log"
lake build MLEST.Feferman.Operational.CommaDiagram MLEST.Feferman.Operational.CommaCocomplete 2>&1 | tee "$out/build.log"
lake env lean --trust=0 AuditFefermanDiagramBridge.lean 2>&1 | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re,sys
from pathlib import Path
expected = re.findall(r'^#print axioms (\S+)$',Path('AuditFefermanDiagramBridge.lean').read_text(),re.M)
reports = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",Path(sys.argv[1]).read_text(),re.M)
if [name for name,_ in reports] != expected:
    raise SystemExit('Incomplete or unexpected axiom reports')
for name,axioms in reports:
    extra = set(re.findall(r'[\w.]+',axioms))-{'propext','Classical.choice','Quot.sound'}
    if extra: raise SystemExit(f'{name}: unexpected axioms {extra}')
print(f'Accepted all {len(reports)} axiom reports.')
PY
lake env leanchecker-paranoid MLEST.Feferman.Operational.CommaCocomplete 2>&1 | tee "$out/paranoid.log"
# This is a targeted audit, not an independent Comparator or five-lock pass.
