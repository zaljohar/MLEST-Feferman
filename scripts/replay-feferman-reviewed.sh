#!/usr/bin/env bash
# Replay checks for the reviewed Feferman source. See FEFERMAN_VERIFICATION.md for scope.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
evidence=${1:-verification-feferman-replay}
mkdir -p "$evidence"
lake env lean --version | tee "$evidence/lean-version.log"
sha256sum -c feferman-reviewed-source.sha256 | tee "$evidence/source-integrity.log"
sha256sum -c corrected-expanded-source.sha256 | tee "$evidence/frozen-expanded.log"
mapfile -t sources < <(find MLEST/Feferman -name '*.lean' -print | sort)
modules=()
for source in "${sources[@]}"; do
    module=${source%.lean}
    modules+=("${module//\//.}")
done
lake build MLEST.MRPPT.Complete "${modules[@]}" 2>&1 | tee "$evidence/build.log"
lake env lean --trust=0 AuditFefermanSmallComma.lean 2>&1 | tee "$evidence/axioms.log"
python3 - "$evidence/axioms.log" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms (\S+)$", Path("AuditFefermanSmallComma.lean").read_text(), re.M)
reports = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
    Path(sys.argv[1]).read_text(),
    re.M,
)
if [name for name, _ in reports] != expected:
    sys.exit("Incomplete or unexpected axiom reports")
for name, axioms in reports:
    extra = set(re.findall(r"[\w.]+", axioms)) - allowed
    if extra:
        sys.exit(f"{name} has unexpected axioms {extra}")
print(f"Accepted all {len(reports)} axiom reports.")
PY
lake env leanchecker-paranoid MLEST.Feferman.ReferenceConsistency 2>&1 | tee "$evidence/consistency-paranoid.log"
lake env leanchecker-paranoid MLEST.Feferman.Operational.SmallCommaKan 2>&1 | tee "$evidence/candidate-paranoid.log"
lake env leanexport MLEST.Feferman.Operational.SmallCommaKan MLEST.Feferman.ReferenceConsistency -- \
    MLEST.Feferman.Operational.feferman_sized_candidate_model_exists \
    MLEST.Feferman.unlimited_reference_consistent >"$evidence/endpoints.ndjson"
sha256sum "$evidence/endpoints.ndjson"
