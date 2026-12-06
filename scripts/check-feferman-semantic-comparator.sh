#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 65536

fixture="$PWD/verification-feferman-remaining-obligations/comparator"
out=${1:-"$PWD/verification-feferman-comparator-replay"}
mkdir -p "$out"
out=$(realpath "$out")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$fixture" && sha256sum -c reference.sha256) | tee "$out/reference-integrity.log"
cp "$fixture/FefermanSemanticReference.lean" "$tmp/"
export COMPARATOR_BWRAP=${COMPARATOR_BWRAP:-"$fixture/bwrap-existing-mounts.sh"}
targets=(
  MLEST.Feferman.Operational.feferman_semantic_candidate_and_consistency
  propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
lake build MLEST.Feferman.Operational.RemainingObligations | tee "$out/solution-build.log"
lake env bash -euc '
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -o FefermanSemanticReference.olean FefermanSemanticReference.lean
  leanexport FefermanSemanticReference -- "$@" >challenge.ndjson
' bash "$tmp" "${targets[@]}" >"$out/reference-build.log" 2>&1
lake env leanexport MLEST.Feferman.Operational.RemainingObligations -- "${targets[@]}" >"$tmp/solution.ndjson"
(cd "$tmp" && sha256sum challenge.ndjson solution.ndjson) >"$out/exports.sha256"
set +e
lake comparator --paranoid --config "$fixture/config.json" \
  --challenge-from-export "$tmp/challenge.ndjson" --solution-from-export "$tmp/solution.ndjson" \
  2>&1 | tee "$out/comparator.log"
status=${PIPESTATUS[0]}
printf 'Comparator exit code: %s\n' "$status" >"$out/status.log"
exit "$status"
