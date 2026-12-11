#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake
scratch=$(mktemp -d "$PWD/.lake/stage16-locks.XXXXXX")
trap 'rm -rf "$scratch"' EXIT

sha256sum -c verification-stage16/reference.sha256

module=MLEST.HUInfinity.ChangeOfSiteSheafEquivalence
targets=(
  MLEST.HUInfinity.ChangeOfSite.represented_sheaf_condition_iff
  MLEST.HUInfinity.ChangeOfSite.representedSheafSliceEquivalenceAt
  propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)

lake build "+$module:olean"
lake env lean --trust=0 -o "$scratch/Stage16Reference.olean" Stage16Reference.lean
lake env bash -euc '
  export LEAN_PATH="$1:$LEAN_PATH"
  shift
  leanexport Stage16Reference -- "$@"
' bash "$scratch" "${targets[@]}" > "$scratch/challenge.ndjson"
lake env leanexport "$module" -- "${targets[@]}" > "$scratch/solution.ndjson"

lake env leanchecker-paranoid "$module"
lake env con-leche --verified --jobs=2 "$scratch/solution.ndjson"
lake env con-ron --verified --jobs=2 "$scratch/solution.ndjson"
lake env lean4lean --config:recDepth=250000 --config:inductiveFuel=50000 \
  --import "$scratch/solution.ndjson"
lake env nanoda_bin verification-stage16/nanoda.json < "$scratch/solution.ndjson" \
  | tee "$scratch/nanoda.log"
grep -Eq '^Checked [0-9]+ declarations with no errors$' "$scratch/nanoda.log"

if [[ -z ${COMPARATOR_BWRAP:-} && ! -e /run/user ]]; then
  install -m 755 verification-feferman-remaining-obligations/comparator/bwrap-existing-mounts.sh \
    "$scratch/bwrap"
  export COMPARATOR_BWRAP="$scratch/bwrap"
fi

lake comparator --config verification-stage16/comparator.json \
  --challenge-from-export "$scratch/challenge.ndjson" \
  --solution-from-export "$scratch/solution.ndjson"
