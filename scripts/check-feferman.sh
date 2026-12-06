#!/usr/bin/env bash
# New checkpoint only; never overwrites the archived MRPPT evidence.
set -euo pipefail
cd "$(dirname "$0")/.."
logs=verification-feferman
mkdir -p "$logs"
for manifest in corrected-expanded-source.sha256 mrppt-draft-source.sha256 mrppt-completion-source.sha256 mrppt-complete-source.sha256 feferman-source.sha256; do
  sha256sum -c "$manifest" | tee "$logs/$manifest.log"
done
command -v lake >/dev/null || { echo 'BLOCKED: pinned Lean/Lake missing'; exit 2; }
lake env lean --version | tee "$logs/toolchain.log"
lake build MLEST.Feferman.ContinuationAuditRoot 2>&1 | tee "$logs/build.log"
lake env lean --trust=0 AuditFeferman.lean 2>&1 | tee "$logs/axioms.log"
if grep -E '\bsorryAx\b|declaration uses .sorry.|\berror:' "$logs/build.log" "$logs/axioms.log"; then
  echo 'Rejected: unresolved proof or error.' >&2; exit 1
fi
python3 - <<'PY'
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
expected=re.findall(r'^#print axioms (\S+)$',Path('AuditFeferman.lean').read_text(),re.M)
reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",Path('verification-feferman/axioms.log').read_text(),re.M)
assert [n for n,_ in reports]==expected,'Axiom inventory does not match'
for name,axs in reports:
    unexpected={a.strip() for a in axs.split(',') if a.strip()}-allowed
    assert not unexpected,(name,unexpected)
print('New axiom inventory accepted for the listed progress endpoints.')
PY
if [[ "${1:-}" == --replay ]]; then
  lake env leanchecker-paranoid MLEST.Feferman.ContinuationAuditRoot 2>&1 | tee "$logs/paranoid.log"
  mapfile -t endpoints < <(sed -n 's/^#print axioms //p' AuditFeferman.lean)
  lake env leanexport MLEST.Feferman.ContinuationAuditRoot -- "${endpoints[@]}" > "$logs/full-export.ndjson"
  sha256sum "$logs/full-export.ndjson" > "$logs/full-export.sha256"
  lake env con-leche --verified --jobs=2 "$logs/full-export.ndjson" 2>&1 | tee "$logs/con-leche.log"
  lake env con-ron --verified --jobs=2 "$logs/full-export.ndjson" 2>&1 | tee "$logs/con-ron.log"
  lake env nanoda_bin verification-mrppt/nanoda.json < "$logs/full-export.ndjson" 2>&1 | tee "$logs/nanoda.log"
  lake env lean4lean --import "$logs/full-export.ndjson" 2>&1 | tee "$logs/lean4lean.log"
fi
echo 'Comparator fixture and full semantic certification for new endpoints remain outstanding.'
