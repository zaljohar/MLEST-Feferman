#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
fixture="$PWD/verification-measurable/comparator"
scratch=$(mktemp -d "$PWD/.lake/hu-measurable.XXXXXX" 2>/dev/null || {
  mkdir -p "$PWD/.lake"
  mktemp -d "$PWD/.lake/hu-measurable.XXXXXX"
})
trap 'rm -rf "$scratch"' EXIT
HU_MEASURABLE_CHECK_DIR="$scratch" bash verify-hu-measurable.sh
if [[ -z ${COMPARATOR_BWRAP:-} && ! -d /run/user ]]; then
  install -m 755 "$fixture/bwrap-existing-mounts.sh" "$scratch/bwrap-existing-mounts.sh"
  export COMPARATOR_BWRAP="$scratch/bwrap-existing-mounts.sh"
fi
lake env bash -euc '
  scratch=$1
  fixture=$2
  export LEAN_PATH="$scratch:${LEAN_PATH:-}"
  lean --trust=0 --root="$fixture" -o "$scratch/HUMeasurableReference.olean"     "$fixture/HUMeasurableReference.lean"
  targets=(
    MLEST.HUInfinity.hu_sheaf_separation_replacement_from_measurable
    MLEST.HUInfinity.hu_two_level_with_replacement_of_measure
    propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
    List eagerReduce Nat String String.mk Char optParam semiOutParam outParam
  )
  leanexport HUMeasurableReference -- "${targets[@]}" > "$scratch/reference.ndjson"
  leanexport HUMeasurableFullEndpoint -- "${targets[@]}" > "$scratch/solution.ndjson"
  lake comparator --config "$fixture/config.json"     --challenge-from-export "$scratch/reference.ndjson"     --solution-from-export "$scratch/solution.ndjson"
' bash "$scratch" "$fixture"
