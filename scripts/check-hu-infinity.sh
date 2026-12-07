#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c HU_INFINITY_SOURCE.sha256
if ! command -v lean >/dev/null || ! command -v lake >/dev/null; then
  echo 'BLOCKED: pinned Lean/Lake missing; no new compilation or verification performed' >&2
  exit 2
fi
lake env lean --version
lake build MLEST.HUInfinity.Endpoint
lake env lean --trust=0 AuditHUInfinity.lean
