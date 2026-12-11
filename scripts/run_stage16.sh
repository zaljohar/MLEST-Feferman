#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/audit_stage16_static.py
python3 scripts/check_slice_finite.py
python3 scripts/check_slice_diamond.py
python3 scripts/check_slice_morphism_functors.py
if ! command -v lake >/dev/null 2>&1; then
  echo 'BLOCKED: lake not installed; no kernel verification performed.' >&2
  exit 127
fi
lake exe cache get
lake build +MLEST.HUInfinity.ChangeOfSiteSheafEquivalence:olean
lake env lean --trust=0 AuditChangeOfSiteStage16.lean
lake env lean --trust=0 AuditChangeOfSiteStage16Semantics.lean
