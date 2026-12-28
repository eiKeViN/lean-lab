#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for m in LaydenSpec QSlice FSlice QTry FTry; do
   lean -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
