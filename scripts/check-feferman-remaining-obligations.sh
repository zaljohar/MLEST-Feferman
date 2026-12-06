#!/usr/bin/env bash
# Additive checks. Previous evidence is not overwritten.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
out=${1:-verification-feferman-remaining-obligations}
mkdir -p "$out"
sha256sum -c feferman-reviewed-source.sha256 | tee "$out/reviewed-integrity.log"
sha256sum -c feferman-diagram-bridge.sha256 | tee "$out/diagram-integrity.log"
sha256sum -c feferman-remaining-obligations.sha256 | tee "$out/new-integrity.log"
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  echo 'BLOCKED: pinned Lean/Lake unavailable; no new kernel verification' | tee "$out/build.log"
  exit 2
fi
lake env lean --version | tee "$out/lean-version.log"
for name in CommaDiagram CommaCocomplete AlgebraicFormulaTranslation OrdinaryAlgebraicSyntax AlgebraicValueSemantics GeneralLimitInterface DiscreteLimitBridge ParallelLimitBridge AlgebraicClosedFormulas RemainingObligations; do
  lake build "MLEST.Feferman.Operational.$name" 2>&1 | tee "$out/build-$name.log"
done
lake env lean --trust=0 AuditFefermanDiagramBridge.lean 2>&1 | tee "$out/diagram-axioms.log"
lake env lean --trust=0 AuditFefermanRemainingObligations.lean 2>&1 | tee "$out/new-axioms.log"
python3 - "$out" <<'PY'
import re,sys
from pathlib import Path
out=Path(sys.argv[1])
for source,log in [('AuditFefermanDiagramBridge.lean','diagram-axioms.log'),('AuditFefermanRemainingObligations.lean','new-axioms.log')]:
    expected=re.findall(r'^#print axioms (\S+)$',Path(source).read_text(),re.M)
    reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",(out/log).read_text(),re.M)
    if [name for name,_ in reports]!=expected: raise SystemExit('Incomplete or unexpected axiom reports: '+source)
    for name,axioms in reports:
        extra=set(re.findall(r'[\w.]+',axioms))-{'propext','Classical.choice','Quot.sound'}
        if extra: raise SystemExit(f'{name}: unexpected axioms {extra}')
    print(f'Accepted {len(reports)} reports for {source}.')
PY
lake env leanchecker-paranoid MLEST.Feferman.Operational.RemainingObligations 2>&1 | tee "$out/paranoid.log"
lake env leanexport MLEST.Feferman.Operational.RemainingObligations MLEST.Feferman.ReferenceConsistency -- \
  MLEST.Feferman.Operational.feferman_semantic_candidate_and_consistency > "$out/endpoints.ndjson"
sha256sum "$out/endpoints.ndjson" | tee "$out/export.sha256"
# An independent statement fixture, external checker runs and semantic audit
# are additional required work; this script does not claim those locks.
