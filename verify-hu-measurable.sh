#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
lake exe cache get
lake build MLEST.HUInfinity.ERFinal MLEST.HUInfinity.MeasurableShift MLEST.HUInfinity.SheafTopos
if [[ -n ${HU_MEASURABLE_CHECK_DIR:-} ]]; then
  mkdir -p -- "$HU_MEASURABLE_CHECK_DIR"
  checked=$(cd -- "$HU_MEASURABLE_CHECK_DIR" && pwd)
else
  checked=$(mktemp -d)
  trap 'rm -rf "$checked"' EXIT
fi
lake env bash -c '
  set -euo pipefail
  checked=$1
  shift
  export LEAN_PATH="$checked:${LEAN_PATH:-}"
  for module in "$@"; do
    printf "\nChecking %s\n" "$module"
    lean --trust=0 --root="$PWD" -o "$checked/$module.olean" "$module.lean"
  done
' bash "$checked" \
  HUMeasurableCylinder \
  HUMeasurableHull \
  HUMeasurableRegular \
  HUMarkedReduction \
  HUMeasurableDiagram \
  HUStageInterpretation \
  HUMeasurableGroundFibers \
  HUReplacementSyntax \
  HUBoundedReplacement \
  HUReplacementTransfer \
  HUAdditionalLawsAssembly \
  HUReplacementAssembly \
  HUMeasurableEndpoint \
  HUMeasurableFullEndpoint
