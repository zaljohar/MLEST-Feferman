#!/usr/bin/env bash
# Verify the two canonical HU endpoints with the explicit partition hypothesis.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536
out=$(realpath -m "${1:-verification-hu-er/replay}")
mkdir -p "$out"
fixture="$PWD/verification-hu-er/comparator"
if [[ ! -f "$fixture/config.json" && -f "$(dirname "$out")/Large-Categories-main/verification-hu-er/comparator/config.json" ]]; then
  fixture="$(dirname "$out")/Large-Categories-main/verification-hu-er/comparator"
fi
mkdir -p .lake
scratch=$(mktemp -d "$PWD/.lake/hu-er.XXXXXX")
export TMPDIR="$scratch"
trap 'rm -rf "$scratch"' EXIT
printf 'check\tstatus\texit\n' >"$out/status.tsv"
failed=0
run() {
  local name=$1
  shift
  local result=0
  "$@" >"$out/$name.log" 2>&1 || result=$?
  if ((result == 0)); then
    printf '%s\tPASS\t0\n' "$name" | tee -a "$out/status.tsv"
  else
    printf '%s\tFAIL\t%s\n' "$name" "$result" | tee -a "$out/status.tsv"
    failed=1
  fi
  return "$result"
}
run source-integrity sha256sum -c verification-hu-er/current-source.sha256 || exit 1
run toolchain lake env lean --version || exit 1
run kernel-build lake build +MLEST.HUInfinity.ERFinal:olean || exit 1
run final-axioms lake env lean --trust=0 AuditERFinal.lean || exit 1
run semantic-groups lake env lean --trust=0 AuditHUErSemanticGroups.lean || true
run audit-inventory python3 - "$out" <<'PY' || true
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
for source, log in [("AuditERFinal.lean", "final-axioms.log"),
                    ("AuditHUErSemanticGroups.lean", "semantic-groups.log")]:
    names = re.findall(r"^#print axioms (\S+)$", Path(source).read_text(), re.M)
    result = (out / log).read_text()
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        result, re.M)
    assert names and [decl for decl, _ in reports] == names, f"Incomplete inventory for {source}"
    for decl, axioms in reports:
        assert set(re.findall(r"[\w.]+", axioms)) <= allowed, f"Unexpected axioms for {decl}"
    if source.startswith("AuditHUEr"):
        assert re.findall(r"^S([1-7]) ", result, re.M) == list("1234567"), "Incomplete semantic groups"
    print(f"{source}: accepted {len(reports)} reports")
PY
run paranoid lake env leanchecker-paranoid MLEST.HUInfinity.ERFinal || true
targets=(
  MLEST.HUInfinity.hu_two_level_from_ER
  MLEST.HUInfinity.hu_feferman_from_ER
  propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
export_hu() {
  lake env leanexport MLEST.HUInfinity.ERFinal -- "${targets[@]}" > "$1"
}
run proof-export export_hu "$scratch/solution.ndjson" || exit 1
run proof-export-repeat export_hu "$scratch/repeated.ndjson" || exit 1
run export-reproducibility cmp "$scratch/solution.ndjson" "$scratch/repeated.ndjson" || true
sha256sum "$scratch/solution.ndjson" "$scratch/repeated.ndjson" >"$out/exports.sha256"
rm -f "$scratch/repeated.ndjson"
run reference-integrity bash -c 'cd "$1" && sha256sum -c reference.sha256' bash "$fixture" || exit 1
cp "$fixture/HUERReference.lean" "$scratch/"
reference_export() {
  lake env bash -euc '
    cd "$1"
    shift
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean --trust=0 -o HUERReference.olean HUERReference.lean
    leanexport HUERReference -- "$@" >challenge.ndjson
  ' bash "$scratch" "${targets[@]}"
}
if run reference-export reference_export; then
  sha256sum "$fixture/HUERReference.lean" "$fixture/config.json" "$scratch/challenge.ndjson" >>"$out/exports.sha256"
  if [[ -z "${COMPARATOR_BWRAP:-}" ]]; then
    install -m 755 "$PWD/verification-feferman-remaining-obligations/comparator/bwrap-existing-mounts.sh" "$scratch/bwrap-existing-mounts"
    export COMPARATOR_BWRAP="$scratch/bwrap-existing-mounts"
  fi
  run comparator lake comparator --config "$fixture/config.json" \
    --challenge-from-export "$scratch/challenge.ndjson" \
    --solution-from-export "$scratch/solution.ndjson" || true
fi
run lean4lean lake env lean4lean --config:recDepth=250000 --config:inductiveFuel=50000 --import "$scratch/solution.ndjson" || true
run con-leche lake env con-leche --verified --jobs=2 "$scratch/solution.ndjson" || true
run con-ron lake env con-ron --verified --jobs=2 "$scratch/solution.ndjson" || true
nanoda_hu() { lake env nanoda_bin verification-mrppt/nanoda.json < "$scratch/solution.ndjson"; }
run nanoda nanoda_hu || true
if [[ -f "$out/hold-exports" && -f "$scratch/solution.ndjson" ]]; then
  printf '%s\n' "$scratch" >"$out/scratch-path"
  for ((i=0; i<150; i++)); do
    [[ -f "$out/release-exports" ]] && break
    sleep 2
  done
fi
exit "$failed"
