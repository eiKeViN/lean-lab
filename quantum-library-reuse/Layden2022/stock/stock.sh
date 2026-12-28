#!/usr/bin/env bash
# Usage: bash stock.sh Q /path/to/qatlib  or bash stock.sh F /path/to/fqfp
# Uses the dependencies already installed by the respective project.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
case "$1" in
 Q) pin=98d8f86bce8b759e9e52c4977b960bd1d5bbf19a ;;
 F) pin=9261b7066fcbab7132fb50ab1afe7b8da51c67c4 ;;
 *) echo 'Expected Q or F' >&2; exit 2 ;;
esac
cd "$2"
test "$(git rev-parse HEAD)" = "$pin"
git diff --exit-code HEAD -- '*.lean' lean-toolchain lake-manifest.json
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$root"/{LaydenSpec,"$1"Proof,Check"$1"}.lean "$work"/
mapfile -t deps < <(awk '/^(public )?import / {print $NF}' "$work/$1Proof.lean")
lake build "${deps[@]}"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in LaydenSpec "$2Proof" "Check$2"; do
    lean -R "$1" -o "$1/$mod.olean" "$1/$mod.lean"
  done' _ "$work" "$1"
