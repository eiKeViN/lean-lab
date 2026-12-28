#!/usr/bin/env bash
# Usage: bash verify.sh /absolute/path/to/qatlib /absolute/path/to/fqfp
# Reproduce both local source slices and both experiments, including the checks.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
q=$(cd "$1" && pwd)
f=$(cd "$2" && pwd)
cd "$work"
python3 "$root/provenance/qslice.py" "$q"
python3 "$root/provenance/fslice.py" "$f"
for x in Q F; do
  patch -s "${x}Slice.lean" < "$root/provenance/${x}Slice.patch"
  cmp "${x}Slice.lean" "$root/isolated/${x}Slice.lean"
  {
    echo 'import LaydenSpec'
    sed -E "s/^((public )?)import (Qatlib|FQFP)\..*/\1import ${x}Slice/" "$root/stock/${x}Proof.lean" | awk '!/^((public )?)import /||!seen[$0]++'
    grep -v '^import ' "$root/stock/Check$x.lean"
  } > "${x}Try.lean"
  cmp "${x}Try.lean" "$root/isolated/${x}Try.lean"
  echo "$x: verified source slice + proof + Target.Layden check"
done
cmp "$root/isolated/LaydenSpec.lean" "$root/stock/LaydenSpec.lean"
